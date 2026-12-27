import Langlands.Stabilization.Geometric.LeviEpsilonFunctions
import Langlands.Stabilization.Geometric.LeviOrbitMeasure
import Langlands.Stabilization.Geometric.LocalOrbitChart

/-! # Orbital integrals of epsilon representatives on the height domain -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula MeasureTheory
open Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u v w t

namespace Langlands.Stabilization.Geometric.LeviEpsilon

open GeometricTests OrbitalLift
attribute [local instance] Component.pointTopology partTopology orbitMeasurableSpace

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {j : M.Indices V}
    (O : V → Tests.{v,w})
    (r : ∀ i : V, (O i).Test →ₗ[ℂ] ((M.localGroup i.val).toMultipleGroup.points → ℂ))
    (hr : ∀ i, Function.Injective (r i))
    (s : Finset V)
    (A : ∀ v : s, Submodule ℂ ((M.localGroup v.val.val).toMultipleGroup.points → ℂ))
    (B : ∀ w : V, Submodule ℂ ((M.localGroup w.val).toMultipleGroup.points → ℂ))

private theorem insert_factor {I : Type*} [Fintype I] {X : I → Type*} {H : I → Type*}
    (l : ∀ i, H i → X i → ℂ) (v : I) (a : H v) (b : ∀ i, H i) (x : ∀ i, X i) :
    l v a (x v) * (∏ i ∈ Finset.univ.erase v, l i (b i) (x i)) =
      ∏ i, l i (Function.update b v a i) (x i) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

/-- Induct on the space of representatives while keeping track of the
exceptional factor and the tests realizing the ordinary factors. -/
theorem functions_induction (P : functions O r s A B → Prop)
    (prod : ∀ (f : functions O r s A B) (v : s) (g : ∀ i, (O i).Test),
      r v (g v) ∈ A v → (∀ i, i ≠ v.val → r i (g i) ∈ B i) →
      (∀ x : M.Points V, f.val x = ∏ i, r i (g i) ⟨x.1 i, x.2 i⟩) → P f)
    (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (smul : ∀ (c : ℂ) f, P f → P (c • f)) (f : functions O r s A B) : P f := by
  let S := singlePlaceSpan s (fun v => A v ⊓ LinearMap.range (r v))
    (fun i => B i ⊓ LinearMap.range (r i))
  let L : S →ₗ[ℂ] functions O r s A B :=
    ((onComponents M V).comp S.subtype).codRestrict _ (fun x => ⟨x.val, x.property, rfl⟩)
  obtain ⟨_, y, hy, rfl⟩ := f
  change P (L ⟨y, hy⟩)
  unfold singlePlaceSpan at hy
  induction hy using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨v, a, b, rfl⟩ := hm
    obtain ⟨d, hd⟩ := a.property.2
    choose e he using fun i => (b i).property.2
    let _ : DecidableEq V := fun _ _ => Classical.propDecidable _
    refine prod _ v (Function.update e v.val d) ?_ ?_ ?_
    · rw [Function.update_self, hd]
      exact a.property.1
    · intro i hi
      rw [Function.update_of_ne hi, he]
      exact (b i).property.1
    · intro x
      have h := insert_factor (fun i => ⇑(r i)) v.val d e (fun i => ⟨x.1 i, x.2 i⟩)
      simp only [hd, he] at h
      exact h
  | zero => exact (map_zero L).symm ▸ zero
  | add x y hx hy ih jh =>
    change P (L (⟨x,hx⟩ + ⟨y,hy⟩))
    rw [map_add]
    exact add _ _ ih jh
  | smul c x hx ih =>
    change P (L (c • ⟨x,hx⟩))
    rw [map_smul]
    exact smul _ _ ih

/-- In the regular rows the distribution transform acts as the identity
on the whole space of representatives. -/
theorem distribution_regular (f : functions O r s A B) :
    distributionProduct O (fun i => regularValues (O i)) (regular O r hr s A B f) =
      regular O r hr s A B f := by
  induction f using functions_induction O r s A B with
  | prod f v g _ _ hf =>
    rw [regular_product O r hr s A B f g hf]
    exact distributionProduct_apply O (fun i => regularValues (O i))
      (fun i => (O i).classOf (g i))
  | zero => rw [map_zero, map_zero]
  | add _ _ hf hg => rw [map_add, map_add, hf, hg]
  | smul _ _ hf => rw [map_smul, map_smul, hf]

variable {Γ : V → Type t} (N : ∀ i, (O i).Q →ₗ[ℂ] (Γ i → ℂ))
    (q : ∀ i, Γ i) (x : W.domain V j) (m : ∀ i : V, QuotientMeasure (x.val i))
    (b : V → ℂˣ)

/-- A tuple of local rows at a point of the central height domain.
The units compare raw integrals with the chosen local coordinates. -/
structure OrbitalRow : Prop where
  integrable : ∀ i (g : (O i).Test), Integrable
    (twistedOrbitFunction (MonoidHom.id _) (x.val i) (fun y => r i g ⟨j i, y⟩)) (m i).ν
  value : ∀ i (g : (O i).Test), orbitalIntegral (x.val i) (m i).ν (fun y => r i g ⟨j i, y⟩) =
    (b i : ℂ) * N i ((O i).classOf g) (q i)

variable {O r N q x m b}

set_option maxHeartbeats 600000 in
/-- Restricting a representative to the height domain and then integrating
it over the conjugacy orbit computes the tensor of the local rows. -/
theorem OrbitalRow.integral (R : OrbitalRow O r N q x m b)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (f : functions O r s A B) :
    Integrable (twistedOrbitFunction (MonoidHom.id _) x
      (fun y => f.val ⟨j, y.val⟩)) (productMeasure hV x m).ν ∧
    orbitalIntegral x (productMeasure hV x m).ν (fun y => f.val ⟨j, y.val⟩) =
      ((∏ i, b i : ℂˣ) : ℂ) * distributionProduct O N (regular O r hr s A B f) q := by
  let L : functions O r s A B →ₗ[ℂ] (W.domain V j → ℂ) :=
    (LinearMap.pi fun y => LinearMap.proj ⟨j, y.val⟩).comp (functions O r s A B).subtype
  change Integrable (twistedOrbitFunction (MonoidHom.id _) x (L f)) _ ∧
    orbitalIntegral x _ (L f) = _
  induction f using functions_induction O r s A B with
  | prod f v g _ _ hf =>
    let d := fun (i : V) (y : ((M.localGroup i.val).component (j i)).points) => r i (g i) ⟨j i, y⟩
    have hd : L f = fun y => ∏ i, d i (y.val i) := funext fun y => hf ⟨j, y.val⟩
    rw [hd, orbitalIntegral_product hV x m d, regular_product O r hr s A B f g hf]
    refine ⟨integrable_product hV x m d (fun i => R.integrable i (g i)), ?_⟩
    have he := distributionProduct_apply O N (fun i => (O i).classOf (g i))
    refine Eq.trans (Finset.prod_congr rfl (fun i _ => R.value i (g i))) ?_
    rw [Finset.prod_mul_distrib, Units.coe_prod]
    exact congrArg (fun z => (∏ i, (b i : ℂ)) * z) (congrFun he q).symm
  | zero =>
    have hz : twistedOrbitFunction (MonoidHom.id _) x (0 : W.domain V j → ℂ) = 0 := by
      funext z
      exact Quotient.inductionOn z fun _ => rfl
    unfold orbitalIntegral twistedOrbitalIntegral
    rw [map_zero, hz, map_zero, map_zero, Pi.zero_apply, mul_zero]
    exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  | add f g hf hg =>
    unfold orbitalIntegral twistedOrbitalIntegral at hf hg ⊢
    rw [map_add, twistedOrbitFunction_add, map_add, map_add, Pi.add_apply, mul_add,
      ← hf.2, ← hg.2]
    exact ⟨hf.1.add hg.1, integral_add hf.1 hg.1⟩
  | smul c f hf =>
    unfold orbitalIntegral twistedOrbitalIntegral at hf ⊢
    rw [map_smul, twistedOrbitFunction_smul, map_smul, map_smul, Pi.smul_apply,
      mul_smul_comm, ← hf.2]
    exact ⟨hf.1.smul c, integral_smul c _⟩

theorem OrbitalRow.invariant {ζ : W.Character} {T : GeometricTests ζ V}
    {D : DistributionBasis ζ V T} {c : ζ.OrbitalClass V}
    (R : OrbitalRow O r N q x m b)
    (h : D.OrbitalRatio c (productMeasure T.arch x m) (∏ i, b i))
    (f : functions O r s A B) (hf : f.val ∘ forgetHeight W V ∈ T.space) :
    D.invariant (D.orbital c) ⟨_, hf⟩ =
      distributionProduct O N (regular O r hr s A B f) q := by
  apply mul_left_cancel₀ (Units.ne_zero (∏ i, b i))
  rw [← h.value_eq]
  exact (R.integral hr s A B T.arch f).2

end Langlands.Stabilization.Geometric.LeviEpsilon

import Langlands.Stabilization.Global.JointTensor

/-! # Grouping the archimedean places and computing the outside level -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace

namespace Langlands.Stabilization.Global

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {D : HeckeData F G} {σ : HeckeData.Symmetries F G}

namespace HeckeData.ProductAt

local notation "A" => AdelicGroupPoints F G
local notation "Ai" => InfiniteAdelicGroupPoints F G
local notation "P" => FinitePlace F

private def splitPlaces (h : ∀ v, Sum.inl v ∈ S) :
    (InfinitePlace F ⊕ ↥(finitePlacesIn S)) ≃ ↥S where
  toFun := Sum.elim (fun v => ⟨.inl v,h v⟩) (selectedFinite S)
  invFun := fun v => match v with
    | ⟨.inl i, _⟩ => .inl i
    | ⟨.inr p, hp⟩ => .inr ⟨p,Finset.mem_preimage.mpr hp⟩
  left_inv := by rintro (i | p) <;> rfl
  right_inv := by rintro ⟨i|p,hp⟩ <;> rfl

private theorem splitProd (h : ∀ v, Sum.inl v ∈ S) (φ : ↥S → ℂ) :
    ∏ v, φ v = (∏ v : InfinitePlace F, φ ⟨.inl v,h v⟩) *
      ∏ p : finitePlacesIn S, φ (selectedFinite S p) := by
  rw [← Fintype.prod_equiv (splitPlaces h) (fun i => φ (splitPlaces h i)) φ (fun _ => rfl),
    Fintype.prod_sum_type]
  rfl

variable (M : D.ProductAt σ S)

private theorem inl_eq (i : InfinitePlace F) (x : A) :
    atPlace F G (.inl i) x = InfiniteAdelicGroupPoints.atPlace F G i (infinite F G x) :=
  atInfinitePlace_eq_atPlace_infinite F G i x

private theorem inr_pair (p : P) (a : Ai) :
    atPlace F G (.inr p) (pair F G a 1) = 1 := by
  change atFinitePlace F G p (pair F G a 1) = 1
  rw [atFinitePlace_eq_finite, finite_pair, map_one]

private theorem regroup (h : ∀ v, Sum.inl v ∈ S) (f : ∀ v : S, D.localTests σ v.val)
    (x : A) : M.tensor f x = jointFactor h f (infinite F G x) *
      (∏ p : finitePlacesIn S, (f (selectedFinite S p)).val (atPlace F G (.inr p.val) x)) *
        D.outsideValue M.K (finitePlacesIn S) x := by
  unfold tensor jointFactor
  rw [splitProd h]
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg (f ⟨.inl i,h i⟩).val (inl_eq i x)

private theorem toRestricted (h : ∀ v, Sum.inl v ∈ S) (f : ∀ v : S, D.localTests σ v.val)
    (u : D.infiniteTests σ) (hu : u.val = jointFactor h f) :
    M.tensor f = D.restricted σ M.K (finitePlacesIn S) u (finiteFactors f) := by
  funext x
  rw [regroup M h, restricted, hu, ← Finset.prod_attach (finitePlacesIn S), Finset.attach_eq_univ]
  congr 2
  apply Finset.prod_congr rfl
  intro p _
  have e : finiteFactors f p.val = f (selectedFinite S p) := by
    unfold finiteFactors
    exact dite_eq_left p.property
  exact congrArg (fun a : D.localTests σ (.inr p.val) =>
    a.val (atPlace F G (.inr p.val) x)) e.symm

private theorem outsideEq {x y : A} (h : ∀ (z : D.X) (p : P), p ∉ finitePlacesIn S →
    (atPlace F G (.inr p) (x * z.val⁻¹) ∈ M.K p ↔
      atPlace F G (.inr p) (y * z.val⁻¹) ∈ M.K p)) :
    D.outsideValue M.K (finitePlacesIn S) x = D.outsideValue M.K (finitePlacesIn S) y := by
  have he : D.OutsideShift M.K (finitePlacesIn S) x = D.OutsideShift M.K (finitePlacesIn S) y := by
    funext z
    apply propext
    unfold OutsideShift
    exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun p =>
      forall_congr' (h z p)
  let value (T : D.X → Prop) : ℂ :=
    if h : ∃ z, T z then ((D.χ h.choose)⁻¹ : ℂˣ).val else 0
  exact congrArg value he

private theorem nonzeroUnit : D.outsideValue M.K (finitePlacesIn S) 1 ≠ 0 := by
  have he : ∃ z, D.OutsideShift M.K (finitePlacesIn S) 1 z := by
    refine ⟨1, map_one _, fun _ _ => map_one _, fun p _ => ?_⟩
    change atPlace F G (.inr p) (1 * (1 : A)⁻¹) ∈ M.K p
    rw [inv_one, one_mul, map_one]
    exact (M.K p).one_mem
  rw [outsideValue, dite_eq_left he]
  exact Units.ne_zero _

private def splice (w : D.symmetric σ) (f : ∀ v : S, D.localTests σ v.val) :
    ∀ v : S, D.localTests σ v.val
  | ⟨.inl i,hi⟩ => f ⟨.inl i,hi⟩
  | ⟨.inr p,_⟩ => ⟨fun x => w.val (ofPlace F G (.inr p) x * 1),
      Submodule.subset_span ⟨w, 1, rfl⟩⟩

private theorem jointMem (h : ∀ v, Sum.inl v ∈ S) (f : ∀ v : S, D.localTests σ v.val)
    (rep : ∀ f, ∃! g, M.Represents f g) : jointFactor h f ∈ D.infiniteTests σ := by
  obtain ⟨w,hw⟩ := M.unit
  have hw1 : w.val 1 ≠ 0 := (hw 1 (awayKernel F G S).one_mem).symm ▸ nonzeroUnit M
  let c := (∏ _p : finitePlacesIn S, w.val 1) * D.outsideValue M.K (finitePlacesIn S) 1
  have hc : c ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun _ _ => hw1)) (nonzeroUnit M)
  obtain ⟨g,hg,_⟩ := rep (splice w f)
  have hm : c • jointFactor h f ∈ D.infiniteTests σ := by
    apply Submodule.subset_span
    refine ⟨g,1,?_⟩
    funext a
    have ho : D.outsideValue M.K (finitePlacesIn S) (pair F G a 1) =
        D.outsideValue M.K (finitePlacesIn S) 1 := by
      apply outsideEq M
      intro z p _
      rw [map_mul, map_mul, inr_pair, map_one]
    rw [Pi.smul_apply, smul_eq_mul, hg.value, regroup M h, infinite_pair, ho]
    have hp : (∏ p : finitePlacesIn S, (splice w f (selectedFinite S p)).val
        (atPlace F G (.inr p.val) (pair F G a 1))) = ∏ _p : finitePlacesIn S, w.val 1 := by
      apply Finset.prod_congr rfl
      intro p _
      change w.val (ofPlace F G (.inr p.val) (atPlace F G (.inr p.val) (pair F G a 1)) * 1) = _
      rw [inr_pair, map_one, one_mul]
    rw [hp, mul_comm c, ← mul_assoc]
    rfl
  simpa only [inv_smul_smul₀ hc] using (D.infiniteTests σ).smul_mem c⁻¹ hm

private theorem trivialAt {k : A} (hk : k ∈ outside (G := G) M.K (finitePlacesIn S))
    (v : S) : atPlace F G v.val k = 1 := by
  rcases v with ⟨i|p,hv⟩
  · change atPlace F G (.inl i) k = _
    rw [inl_eq, hk.1, map_one]
    rfl
  · exact hk.2.1 p (Finset.mem_preimage.mpr hv)

private theorem level (f : ∀ v : S, D.localTests σ v.val)
    (rep : ∀ f, ∃! g, M.Represents f g) (ht : M.TwistPreserves) :
    M.tensor f ∈ D.atLevel M.K (finitePlacesIn S) := by
  obtain ⟨g,hg,_⟩ := rep f
  refine ⟨hg.value ▸ g.property.1, ?_⟩
  intro k hk x
  have hk' := ht k hk
  constructor
  · unfold tensor
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro v _
      rw [map_mul, trivialAt M hk, one_mul]
    · apply outsideEq M
      intro z p hp
      rw [mul_assoc, map_mul]
      exact mul_mem_cancel_left (hk.2.2 p hp)
  · unfold tensor
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro v _
      rw [map_mul, trivialAt M hk', mul_one]
    · apply outsideEq M
      intro z p hp
      have hz : D.θ k * z.val⁻¹ = z.val⁻¹ * D.θ k :=
        Subgroup.mem_center_iff.mp (D.central (D.X.inv_mem z.property)) _
      rw [mul_assoc, hz, ← mul_assoc, map_mul]
      exact mul_mem_cancel_right (hk'.2.2 p hp)

end HeckeData.ProductAt

open HeckeData.ProductAt in
theorem jointTensor : JointTensorStatement := by
  intro hprod hplace F _ _ S h
  refine ⟨splitProd h, ?_⟩
  intro G _ D σ M f
  have rep := (hprod hplace).1 M
  refine ⟨⟨⟨_, jointMem M h f rep⟩, rfl, toRestricted M h f _ rfl⟩, level M f rep⟩

end Langlands.Stabilization.Global

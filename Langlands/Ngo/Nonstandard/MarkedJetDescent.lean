import Langlands.Ngo.Nonstandard.MarkedDiscExtension
import Langlands.Ngo.Nonstandard.GenericSimple
import Langlands.AlgebraicGeometry.SurjectiveReducedEpi
import Mathlib.FieldTheory.AlgebraicClosure

/-! # Rationality of prescribed jets over intermediate fields -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.SurjectiveReducedEpi
open CommRingCat (ofHom)

namespace Langlands.Ngo.Nonstandard
open Hitchin Hitchin.JetFlat DeltaCodimension

namespace MarkedDisc
variable {k K L Ω : Type u} [Field k] [Field K] [Field L] [Field Ω]
    {X A : Over (sp k)} {C : Over X.left} {n N : ℕ} {I : Type u}

/-- An embedding of an algebraic field of constants factors through every
algebraically closed intermediate field containing the ground field. -/
theorem factor_constants [Algebra k K] [Algebra.IsAlgebraic k K] [IsAlgClosed L]
    (χ : K →+* Ω) (φ : L →+* Ω) (t : sp L ⟶ sp k)
    (h : sm χ ≫ sm (algebraMap k K) = sm φ ≫ t) :
    ∃ ψ : K →+* L, sm ψ ≫ sm (algebraMap k K) = t ∧ φ.comp ψ = χ := by
  let := (Spec.preimage t).hom.toAlgebra
  let := φ.toAlgebra
  let := (φ.comp (Spec.preimage t).hom).toAlgebra
  have : IsScalarTower k L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let g : K →ₐ[k] Ω := { χ with
    commutes' := fun x => by
      have hh := congrArg Spec.preimage h
      simp only [sm, Spec.preimage_comp, Spec.preimage_map] at hh
      exact ConcreteCategory.congr_hom hh x }
  have hr (x : K) : ∃ y : L, φ y = χ x := by
    have hx : g x ∈ algebraicClosure L Ω := mem_algebraicClosure_iff.mpr
      ((Algebra.IsAlgebraic.isAlgebraic (R := k) x).algHom g |>.tower_top L)
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure L Ω)] at hx
    exact hx
  choose f hf using hr
  let ψ : K →+* L :=
    { toFun := f
      map_zero' := φ.injective (by rw [hf, map_zero, map_zero])
      map_one' := φ.injective (by rw [hf, map_one, map_one])
      map_add' := fun x y => φ.injective (by rw [hf, map_add, map_add, hf, hf])
      map_mul' := fun x y => φ.injective (by rw [hf, map_mul, map_mul, hf, hf]) }
  have hc : φ.comp ψ = χ := RingHom.ext hf
  refine ⟨ψ, ?_, hc⟩
  have : Epi (sm φ) := epi_SpecMap_of_fields (ofHom φ)
  rw [← cancel_epi (sm φ), ← Category.assoc, sm_comp, hc, h]

variable {t : sp K ⟶ sp k} {σ : sp Ω ⟶ sp k}

theorem tuple_change (δ : Fin n → FormalDisc X t) (a : ∀ i, DiscTrivialization C (δ i) I)
    (χ : K →+* Ω) (hχ : sm χ ≫ t = σ) (p : Parameter X C (Over.mk t)) :
    jetTuple (N := N) χ hχ δ a
        ((Over.pullback X.hom).map (Over.homMk (sm χ) hχ : Over.mk σ ⟶ Over.mk t) ≫ p) =
      χ ∘ jetTuple (RingHom.id K) spec_id_comp δ a p := by
  funext j
  rw [← jetEquiv_field, ← jetEquiv_field]
  exact jetEquiv_change δ a spec_id_comp hχ χ (RingHom.comp_id χ) hχ p j

/-- The geometric tuple is the image of one section defined over the
field of the marked discs. The rest of the section may vary freely. -/
def HasReference (e : (schemeYoneda (sp k)).obj A ≅ base X C) (b : sp Ω ⟶ A.left)
    (δ : Fin n → FormalDisc X t) (a : ∀ i, DiscTrivialization C (δ i) I)
    (χ : K →+* Ω) (hb : b ≫ A.hom = sm χ ≫ t) (N : ℕ) : Prop :=
  ∃ p : Parameter X C (Over.mk t), jetTuple (N := N) χ rfl δ a (pointSection e b hb) =
    χ ∘ jetTuple (RingHom.id K) spec_id_comp δ a p

theorem HasReference.descend {e : (schemeYoneda (sp k)).obj A ≅ base X C} {b : sp Ω ⟶ A.left}
    {δ : Fin n → FormalDisc X t} {a : ∀ i, DiscTrivialization C (δ i) I}
    {χ : K →+* Ω} {hb : b ≫ A.hom = sm χ ≫ t} (ref : HasReference e b δ a χ hb N)
    {u : sp L ⟶ sp k} (ψ : K →+* L) (hψ : sm ψ ≫ t = u) (φ : L →+* Ω)
    (hc : φ.comp ψ = χ) (hb' : b ≫ A.hom = sm φ ≫ u)
    {J : Type u} (s : ∀ i, DiscTrivialization C (extend (δ i) ψ hψ) J) :
    ∃ w : Fin n × (J × Fin N) → L,
      jetTuple φ rfl (fun i => extend (δ i) ψ hψ) s (pointSection e b hb') = φ ∘ w := by
  obtain ⟨p, hp⟩ := ref
  let d i := extend (δ i) ψ hψ
  let f : Over.mk u ⟶ Over.mk t := Over.homMk (sm ψ) hψ
  let g : Over.mk (sm φ ≫ u) ⟶ Over.mk u := Over.homMk (sm φ) rfl
  let q := (Over.pullback X.hom).map f ≫ p
  refine ⟨jetTuple (RingHom.id L) spec_id_comp d s q, ?_⟩
  rw [← tuple_change d s φ rfl q]
  have hχ : sm χ ≫ t = sm φ ≫ u := hb.symm.trans hb'
  apply jet_eq_extend ψ hψ δ a s φ rfl χ hχ hc
  change _ = jetTuple χ hχ δ a ((Over.pullback X.hom).map g ≫ (Over.pullback X.hom).map f ≫ p)
  rw [← Category.assoc, ← Functor.map_comp]
  have he : g ≫ f = (Over.homMk (sm χ) hχ : Over.mk (sm φ ≫ u) ⟶ Over.mk t) := by
    apply Over.OverMorphism.ext
    exact (sm_comp ψ φ).trans (by rw [hc]; rfl)
  rw [he, tuple_change]
  have aux (σ : sp Ω ⟶ sp k) (h : sm χ ≫ t = σ) (h' : b ≫ A.hom = σ) :
      jetTuple (N := N) χ h δ a (pointSection e b h') = χ ∘ jetTuple (RingHom.id K) spec_id_comp δ a p := by
    subst σ
    exact hp
  exact aux _ hχ hb'

end MarkedDisc

namespace CameralChartData
attribute [local instance] affine finiteI characters cocharacters freeM finiteM freeN finiteN red
  group finiteΘ finiteP etale onto finite_weylGroup
variable {k K Ω : Type u} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra.IsAlgebraic k K]
    {X A : Over (sp k)} (H : CameralChartData.{u,v,w,z} X) {D : LineBundle X.left}
    {n N : ℕ} {I : Type u}

theorem rationalMarks_of_reference
    {e : (schemeYoneda (sp k)).obj A ≅ base X (H.E.twistedBase D)} {b : sp Ω ⟶ A.left}
    {δ : Fin n → FormalDisc X (sm (algebraMap k K))}
    {a : ∀ i, DiscTrivialization (H.E.twistedBase D) (δ i) I}
    {χ : K →+* Ω} {hb : b ≫ A.hom = sm χ ≫ sm (algebraMap k K)}
    (hd : Function.Injective fun i => (δ i).point) (ref : MarkedDisc.HasReference e b δ a χ hb N) :
    H.RationalMarks e b (fun i => sm χ ≫ (δ i).point) (ToralDisc.Index H.M) N := by
  constructor
  · have : Epi (sm χ) := epi_SpecMap_of_fields (ofHom χ)
    exact fun _ _ h => hd ((cancel_epi (sm χ)).mp h)
  intro L _ _ φ t hb'
  obtain ⟨ψ, hψ, hc⟩ := MarkedDisc.factor_constants χ φ t (hb.symm.trans hb')
  let d i := MarkedDisc.extend (δ i) ψ hψ
  have ht (i : Fin n) : Nonempty (DiscTrivialization (H.E.twistedBase D) (d i) (ToralDisc.Index H.M)) := by
    obtain ⟨r⟩ := DiscCover.lineFrame (d i).toCurve D
    obtain ⟨s, _⟩ := H.discriminantChart (d i) r (Equiv.ulift : ToralDisc.Index H.M ≃ _)
    exact ⟨s⟩
  let s i := (ht i).some
  obtain ⟨w, hw⟩ := ref.descend ψ hψ φ hc hb' s
  refine ⟨d, s, ?_, ?_⟩
  · intro i
    unfold d
    rw [MarkedDisc.point_extend, ← Category.assoc, sm_comp, hc]
  · intro i
    exact ⟨fun j => w (i, j), funext fun j => congrFun hw (i, j)⟩

end CameralChartData
end Langlands.Ngo.Nonstandard

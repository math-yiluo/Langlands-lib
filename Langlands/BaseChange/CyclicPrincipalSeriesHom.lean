import Langlands.BaseChange.UnramifiedWeylJacquetSupport.Weyl
import Langlands.Representation.Filtration.HomBounds
import Langlands.Representation.Parabolic.NaturalFirstAdjointness
import Langlands.Representation.Unramified.SphericalBorelCoefficient

/-! # Multiplicity one for maps between regular unramified principal series -/

noncomputable section

namespace Langlands.BaseChange.CyclicPrincipalSeriesHom

open GeneralLinear Correspondence Unramified Unramified.SphericalExistence
open CuspidalSupport Geometric CategoryTheory WeylJacquet
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality principalSeries)
open GeneralLinear.Iwasawa (IsUniformizingElement)

universe u

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {r : ℕ}

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

set_option hygiene false in
local notation "B" => borelShape r
set_option hygiene false in
local notation "M" => (borelShape r).Levi F.Carrier
local notation "Z" => Fin (r + 1) → ℂˣ
local notation "W" => Equiv.Perm (Fin (r + 1))

private theorem length_le_one_of_lines {G : Type*} [Monoid G] {U V : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G U) (σ : Representation ℂ G V)
    (e : U ≃ₗ[ℂ] ℂ) (e' : V ≃ₗ[ℂ] ℂ) : HomSpace.length ρ σ ≤ 1 := by
  let E : ρ.IntertwiningMap σ →ₗ[ℂ] ℂ :=
    { toFun := fun f => e' (f (e.symm 1))
      map_add' := fun f g => map_add e' (f (e.symm 1)) (g (e.symm 1))
      map_smul' := fun c f => map_smul e' c (f (e.symm 1)) }
  have hE : Function.Injective E := by
    intro f g h
    have he : f (e.symm 1) = g (e.symm 1) := e'.injective h
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change f x = g x
    have hx : x = e x • e.symm 1 := by
      apply e.injective
      simp
    conv_lhs => rw [hx, map_smul, he]
    conv_rhs => rw [hx, map_smul]
  exact (Module.length_le_of_injective E hE).trans_eq (Module.length_eq_one ℂ ℂ)

private theorem length_eq_zero_of_scalar_ne {G : Type*} [Monoid G] {U V : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G U) (σ : Representation ℂ G V) (m : G) {a b : ℂ}
    (ha : ∀ v, ρ m v = a • v) (hb : ∀ v, σ m v = b • v) (hab : a ≠ b) :
    HomSpace.length ρ σ = 0 := by
  apply Module.length_eq_zero_iff.mpr
  refine ⟨fun f g => ?_⟩
  have hz (t : ρ.IntertwiningMap σ) (v : U) : t v = 0 := by
    have h : t (ρ m v) = σ m (t v) := LinearMap.congr_fun (t.isIntertwining' m) v
    rw [ha v, map_smul, hb (t v)] at h
    apply (smul_eq_zero.mp (show (a - b) • t v = 0 by rw [sub_smul, h, sub_self])).resolve_left
    exact sub_ne_zero.mpr hab
  ext v
  exact (hz f v).trans (hz g v).symm

set_option backward.isDefEq.respectTransparency false in
/-- The Hom space from a regular unramified principal series to a permutation of its
inducing tuple has length at most one. -/
theorem principalSeriesOfTuple_hom_length_le_one (z : Z) (hz : Function.Injective z) (w : W) :
    HomSpace.length (principalSeriesOfTuple F z) (principalSeriesOfTuple F (z ∘ w)) ≤ 1 := by
  classical
  let T := F.canonicalTopologicalData
  let := T.leviTopologicalGroup B
  let σ := (B).blockTensor (blockCharacters F z)
  let τ := (B).blockTensor (blockCharacters F (z ∘ w))
  let A : SmoothRep.{0, u, 0} ℂ M := SmoothRep.of σ
    (FiniteTensor.isAdmissible_external _ (blockCharacters_isAdmissible F z)).1
  have ha : LevisAssociated (F := F.Carrier) B B := ⟨1, singleton_conjugatesLevi F 1⟩
  obtain ⟨_, m, e, s, hs⟩ := associatedJacquetFiltration.{u, 0} F T (r + 1)
    B B A (singleton_isLeviQuasicuspidal F σ) ha
  let perm : MinimalConjugatingPermutations (F := F.Carrier) B B ≃ W :=
    { toFun := fun a => a.val.val
      invFun := fun a => ⟨⟨a, singleton_minimal a⟩, singleton_conjugatesLevi F a⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => rfl }
  let enum : Fin m ≃ W := e.trans (perm.trans (Equiv.inv _))
  let i₀ := enum.symm w
  let C := (PiTensorProduct.constantBaseRingEquiv (Fin (B).length) ℂ).toLinearEquiv
  have hzero (i : Fin m) (hi : i ≠ i₀) : HomSpace.length (s.gradedRepresentation i).ρ τ = 0 := by
    obtain ⟨j⟩ := hs i
    rw [HomSpace.length_congr_left τ j]
    have he : enum i ≠ w := fun h => hi (enum.injective (h.trans (enum.apply_symm_apply w).symm))
    obtain ⟨k, hk⟩ : ∃ k, (enum i) k ≠ w k := by
      by_contra! h
      exact he (Equiv.ext h)
    refine length_eq_zero_of_scalar_ne _ τ (borelUniformizerLevi F r k)
      (a := (z ∘ enum i) k) (b := (z ∘ w) k)
      (fun x => ?_) (fun x => ?_) ?_
    · have h := transport_blockTensor_eq_smul F z (perm (e i)) (borelUniformizerLevi F r k) x
      rw [borelCharacter_uniformizer] at h
      exact h
    · simpa only [borelCharacter_uniformizer] using
        blockTensor_eq_smul F (z ∘ w) (borelUniformizerLevi F r k) x
    · exact fun h => hk (hz (Units.ext h))
  have hone : HomSpace.length (s.gradedRepresentation i₀).ρ τ ≤ 1 := by
    obtain ⟨j⟩ := hs i₀
    rw [HomSpace.length_congr_left τ j]
    exact length_le_one_of_lines _ τ C C
  let adj := Parabolic.FirstAdjointness.equiv T B (isSmooth_principalSeriesOfTuple F z) (σ := τ)
  exact adj.length_eq.trans_le ((HomSpace.length_le_of_single_piece s τ i₀ hzero).trans hone)

set_option backward.isDefEq.respectTransparency false in
/-- Two maps of scalar Borel principal series with regular permuted parameters are
proportional if the comparison map is nonzero. -/
theorem scalarPrincipalSeries_exists_smul_eq
    {ϖ : F.Carrierˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F.Carrier) ϖ)
    {q : ℕ} (hq : IsResidueCardinality (F := F.Carrier) q) (z : Z) (hz : Function.Injective z)
    (w : W) (f g : (principalSeries hϖ r hq z).IntertwiningMap (principalSeries hϖ r hq (z ∘ w)))
    (hf : f ≠ 0) : ∃ c : ℂ, g = c • f := by
  let e := scalarPrincipalSeriesEquiv F hϖ hq z
  let d := scalarPrincipalSeriesEquiv F hϖ hq (z ∘ w)
  let V := principalSeries hϖ r hq z
  let Y := principalSeries hϖ r hq (z ∘ w)
  let P := principalSeriesOfTuple F z
  let Q := principalSeriesOfTuple F (z ∘ w)
  let E : V.IntertwiningMap Y →ₗ[ℂ] P.IntertwiningMap Q :=
    { toFun := fun A => d.toIntertwiningMap.comp (A.comp e.symm.toIntertwiningMap)
      map_add' := by
        intro A A'
        apply Representation.IntertwiningMap.ext
        exact LinearMap.ext fun x => map_add d (A (e.symm x)) (A' (e.symm x))
      map_smul' := by
        intro c A
        apply Representation.IntertwiningMap.ext
        exact LinearMap.ext fun x => map_smul d c (A (e.symm x)) }
  have hE : Function.Injective E := by
    intro A A' h
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply d.injective
    have hh := DFunLike.congr_fun h (e x)
    change d (A (e.symm (e x))) = d (A' (e.symm (e x))) at hh
    rw [e.symm_apply_apply] at hh
    exact hh
  have h : HomSpace.length V Y ≤ 1 :=
    (Module.length_le_of_injective E hE).trans (principalSeriesOfTuple_hom_length_le_one F z hz w)
  exact HomSpace.exists_smul_eq_of_length_le_one V Y h f g hf

end Langlands.BaseChange.CyclicPrincipalSeriesHom

namespace Langlands.BaseChange

open Unramified

universe u

/-- A regular tuple and any permutation of it give principal series whose intertwining
space has complex length at most one. -/
def CyclicPrincipalSeriesHomStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (r : ℕ)
    (z : Fin (r + 1) → ℂˣ) (_hz : Function.Injective z) (w : Equiv.Perm (Fin (r + 1))),
    HomSpace.length (principalSeriesOfTuple F z) (principalSeriesOfTuple F (z ∘ w)) ≤ 1

theorem cyclicPrincipalSeriesHom : CyclicPrincipalSeriesHomStatement.{u} := by
  intro p hp F r z hz w
  exact CyclicPrincipalSeriesHom.principalSeriesOfTuple_hom_length_le_one F z hz w

end Langlands.BaseChange

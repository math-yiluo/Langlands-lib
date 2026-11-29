import Langlands.LinearAlgebra.SmallRootDatumGaloisTrivial
import Langlands.GroupScheme.Rational.AnisotropicGaloisFixedCharacters
import Langlands.GroupScheme.Reductive.AbsoluteFiniteCartanProof
import Langlands.GroupScheme.Reductive.RootDatumGaloisCoroots
import Langlands.GroupScheme.SimplyConnected.TypeARankOneOrbit
import Langlands.GroupScheme.SimplyConnected.OuterTypeAQuadraticExtension
import Langlands.GroupScheme.SimplyConnected.InnerTypeANormOneStatement

/-!
# Small anisotropic groups over fields without extensions of degree at most four

Over a field without extensions of degree `2`, `3` or `4`, an anisotropic semisimple group
with at least one absolute root and at most four absolute simple roots is an inner form of
type `A₄`: statement `SmallAnisotropicInnerTypeAStatement`, proved by
`smallAnisotropicInnerTypeA`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.LinearAlgebra.RationalSpan

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme

/-- The field `F` has no finite extension of degree `2`, `3` or `4`. -/
def HasNoExtensionOfDegreeAtMostFour (F : Type u) [Field F] : Prop :=
  ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E],
    Module.finrank F E ≤ 4 → Module.finrank F E = 1

namespace IsRootDatumOf

variable {k : Type u} [Field k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {i : T.toGrp ⟶ G} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [Mono i.hom.hom.left]
  {J : Type*} {P : RootDatum J (characterLattice T) (cocharacterLattice T)}
  (hP : IsRootDatumOf i P) [P.IsReduced]

include hP

/-- The matrix of pairings of the simple roots of the root datum of a split torus is a
Cartan matrix of finite type. -/
theorem pairing_isFiniteCartan [Finite J] [DecidableEq J] (hT : IsSplitTorus T.toGrp)
    (b : P.Base) :
    (Matrix.of fun u v : b.support => P.pairing u.1 v.1).IsFiniteCartan := by
  have hf := hT.finite_relativeRoots i
  let : Finite (relativeRoots i) := hf.to_subtype
  let Q := hP.relativeRootReflectionData.rootPairing hT hf
  let bQ : Q.Base := hP.rationalBase hT hf b
  let e : b.support ≃ bQ.support := hP.rationalBaseSupportEquiv hT hf b
  let : Q.IsRootSystem := hP.relativeRootReflectionData.rootPairing_isRootSystem hT hf
  let : Q.IsCrystallographic :=
    hP.relativeRootReflectionData.rootPairing_isCrystallographic hT hf
  have he (a c : b.support) : P.pairing a.1 c.1 = bQ.cartanMatrix (e a) (e c) := by
    rw [hP.cartanMatrix_rationalBaseSupportEquiv hT hf b a c]
    change P.pairing a.1 c.1 = P.pairingIn ℤ a.1 c.1
    simpa using (P.algebraMap_pairingIn ℤ a.1 c.1).symm
  classical
  have hN := bQ.cartanMatrix_isFiniteCartan
  refine ⟨fun i => (he i i).trans (hN.diag _), fun i j hij => ?_, fun i j => ?_, ?_⟩
  · change P.pairing i.1 j.1 ≤ 0
    rw [he]
    exact hN.offDiag_nonpos _ _ (e.injective.ne hij)
  · change P.pairing i.1 j.1 = 0 ↔ P.pairing j.1 i.1 = 0
    rw [he, he]
    exact hN.zero_comm _ _
  · obtain ⟨d, hd, hpos⟩ := hN.exists_posDef
    refine ⟨d ∘ e, fun i => hd (e i), ?_⟩
    convert hpos.submatrix e.injective using 1
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.submatrix_apply, Function.comp_apply, Matrix.of_apply,
      he]

end IsRootDatumOf

namespace TitsIndexData

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G)

/-- The kernel of the Galois action on the absolute root datum is open. -/
theorem galoisAction_ker_isOpen :
    IsOpen (d.pinning.galoisAction.ker :
      Set (SeparableClosure K ≃ₐ[K] SeparableClosure K)) := by
  obtain ⟨L, hL, hfix⟩ := starActionContinuity K (SeparableClosure K) G d.pinning
  refine Subgroup.isOpen_mono (H₁ := L.fixingSubgroup) ?_ L.fixingSubgroup_isOpen
  intro σ hσ
  exact MonoidHom.mem_ker.mpr (hfix σ ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ)).1

/-- Over a field without extensions of degree at most four, a subgroup of finite index at
most four of the absolute Galois group containing the kernel of the action on the root
datum is the whole group. -/
theorem eq_top_of_index_le_four (hK : HasNoExtensionOfDegreeAtMostFour K)
    (H : Subgroup (SeparableClosure K ≃ₐ[K] SeparableClosure K))
    (hker : d.pinning.galoisAction.ker ≤ H) (h0 : H.index ≠ 0) (h4 : H.index ≤ 4) :
    H = ⊤ := by
  have hopen : IsOpen (H : Set (SeparableClosure K ≃ₐ[K] SeparableClosure K)) :=
    Subgroup.isOpen_mono hker d.galoisAction_ker_isOpen
  have hclosed := Subgroup.isClosed_of_isOpen _ hopen
  let E := IntermediateField.fixedField H
  have hfix : E.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, hclosed⟩
  have hrank : Module.finrank K E = H.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, hfix]
  have : FiniteDimensional K E := Module.finite_of_finrank_pos (by omega)
  have h1 := hK E (hrank ▸ h4)
  exact Subgroup.index_eq_one.mp (hrank ▸ h1)

/-- Over a field without extensions of degree at most four, the image of the absolute
Galois group in the automorphism group of the root datum has no proper subgroup of finite
index at most four. -/
theorem range_galoisAction_eq_top_of_index_le_four (hK : HasNoExtensionOfDegreeAtMostFour K)
    (H : Subgroup d.pinning.galoisAction.range) (h0 : H.index ≠ 0) (h4 : H.index ≤ 4) :
    H = ⊤ := by
  let ρ := d.pinning.galoisAction
  have hsurj : Function.Surjective ρ.rangeRestrict := ρ.rangeRestrict_surjective
  have hindex : (H.comap ρ.rangeRestrict).index = H.index :=
    Subgroup.index_comap_of_surjective H hsurj
  have hker : ρ.ker ≤ H.comap ρ.rangeRestrict := by
    intro σ hσ
    have h1 : ρ.rangeRestrict σ = 1 := Subtype.ext (MonoidHom.mem_ker.mp hσ)
    exact Subgroup.mem_comap.mpr (h1 ▸ H.one_mem)
  have htop := d.eq_top_of_index_le_four hK _ hker (hindex ▸ h0) (hindex ▸ h4)
  apply Subgroup.index_eq_one.mp
  rw [← hindex, htop, Subgroup.index_top]

/-- In an anisotropic group the absolute Galois group moves some root, if there is one. -/
theorem isEmpty_rootIndex_of_galoisAction_fixed (han : IsAnisotropic G)
    (hfix : ∀ (σ : SeparableClosure K ≃ₐ[K] SeparableClosure K) (i : d.pinning.rootIndex),
      (d.pinning.galoisAction σ).indexEquiv i = i) : IsEmpty d.pinning.rootIndex := by
  refine ⟨fun i => ?_⟩
  have hz := han.galoisFixed_character_eq_zero (i := d.pinning.inclusion) d.maximalTorus.2.1
    (isTorus_of_isSplitTorus_baseChange (SeparableClosure K) d.pinning.isSplitTorus)
    (SeparableClosure K) (d.pinning.rootDatum.root i) (fun σ => ?_)
  · exact d.pinning.rootDatum.ne_zero i hz
  · rw [← IsRootDatumOf.galoisRootIndexEquiv_root K (SeparableClosure K) d.pinning.inclusion
      d.pinning.isRootDatum σ i]
    exact congrArg _ (hfix σ i)

/-- **Small anisotropic groups are inner forms of type `A₄`.** Over a field without
extensions of degree at most four, an anisotropic semisimple group with at least one and at
most four absolute simple roots is an inner form of type `A₄`. -/
theorem hasInnerTypeA_four_of_card_le_four (hK : HasNoExtensionOfDegreeAtMostFour K)
    (han : IsAnisotropic G) (hne : Nonempty d.pinning.rootIndex)
    (hcard : Nat.card d.Vertex ≤ 4) : d.HasInnerTypeA 4 := by
  classical
  let p := d.pinning
  let : IsAffineHom
      ((GroupScheme.baseChange (algebraBaseMap K (SeparableClosure K))).obj G).X.hom :=
    p.isConnectedReductive.isAffineHom
  let : LocallyOfFiniteType
      ((GroupScheme.baseChange (algebraBaseMap K (SeparableClosure K))).obj G).X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom _)
    infer_instance
  let : IsClosedImmersion ((GroupScheme.baseChange
      (algebraBaseMap K (SeparableClosure K))).map p.inclusion).hom.hom.left :=
    p.isMaximalTorus.2.1
  let := p.isReduced
  have hfin := p.isRootDatum.pairing_isFiniteCartan p.isSplitTorus p.base
  have hcard' : p.base.support.card ≤ 4 := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact hcard
  rcases Langlands.LinearAlgebra.SmallRootDatum.index_fixed_or_typeA p.rootDatum p.base hcard'
    hfin p.galoisAction.range.subtype
    (fun H => d.range_galoisAction_eq_top_of_index_le_four hK H) with hfixed | ⟨e, hA⟩
  · have := d.isEmpty_rootIndex_of_galoisAction_fixed han
      (fun σ i => hfixed ⟨p.galoisAction σ, σ, rfl⟩ i)
    exact (IsEmpty.false hne.some).elim
  · have hA' : ∀ a b, d.cartan a b = CartanMatrix.A 4 (e a) (e b) := hA
    have hstar : d.StarIsTrivial := by
      by_contra hnot
      have h2 := (d.starImagePair_of_A e hA' hnot).finrank_starField
      have : FiniteDimensional K d.starField := Module.finite_of_finrank_eq_succ h2
      have h1 := hK d.starField (by omega)
      omega
    exact ⟨by norm_num, ⟨e, hA'⟩, hstar⟩

end TitsIndexData

/-- **Small anisotropic groups are inner forms of type `A₄`.** Let `K` be a field without
extensions of degree `2`, `3` or `4`, and let `G` be an anisotropic semisimple group over
`K` with Tits index data `d`, having at least one absolute root and at most four absolute
simple roots. Then the Cartan matrix of `d` is of type `A₄` and the star action of the
absolute Galois group on the simple roots is trivial. -/
def SmallAnisotropicInnerTypeAStatement : Prop :=
  ∀ (K : Type u) [Field K] (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G),
    HasNoExtensionOfDegreeAtMostFour K → IsAnisotropic G → Nonempty d.pinning.rootIndex →
      Nat.card d.Vertex ≤ 4 → d.HasInnerTypeA 4

theorem smallAnisotropicInnerTypeA : SmallAnisotropicInnerTypeAStatement.{u} :=
  fun _ _ _ _ _ d hK han hne hcard => d.hasInnerTypeA_four_of_card_le_four hK han hne hcard

end Langlands.GroupScheme

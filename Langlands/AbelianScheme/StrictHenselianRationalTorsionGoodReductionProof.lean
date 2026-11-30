import Langlands.AbelianScheme.StrictHenselianRationalTorsionGoodReductionStatement
import Langlands.AbelianScheme.AbelianReductionProof
import Langlands.AbelianScheme.CommutativeChevalleyProof
import Langlands.AbelianScheme.NeronTorsionSpecialization
import Langlands.AbelianScheme.NeronTorusRank
import Langlands.AbelianScheme.PrimePowerTorsionProperness

/-! # Good reduction from rational prime-power torsion on a strict trait -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace Langlands.AbelianScheme

open Langlands.GroupScheme.Tate

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An abelian Chevalley quotient of the geometric special identity component
completes the good reduction criterion from rational prime-power torsion. -/
theorem strictHenselianRationalTorsionGoodReduction_of_commutativeChevalley
    (chevalley : CommutativeChevalleyStatement.{u}) :
    StrictHenselianRationalTorsionGoodReductionStatement.{u} := by
  intro V K _ _ _ _ _ _ B N W _ _ _ _ _ _ _ hmax hsep L _ _ _ _ hmaps ℓ hℓ hunit hrat
  let : Algebra.IsSeparable (ResidueField V) (ResidueField W) := hsep
  let : Algebra V L := ((algebraMap K L).comp (algebraMap V K)).toAlgebra
  let : IsScalarTower V K L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower V W L := IsScalarTower.of_algebraMap_eq' hmaps.symm
  obtain ⟨g, hg⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension
    B.X.left _ B.X.hom inferInstance (GeometricallyConnected.connectedSpace_of_subsingleton
      (f := B.X.hom))
  let k := AlgebraicClosure (ResidueField V)
  let s := geometricSpecialPoint V
  let G := N.geometricSpecialFibre
  let : QuasiCompact N.group.X.hom := N.property.quasiCompact
  let : QuasiCompact G.X.hom := inferInstanceAs (QuasiCompact (pullback.snd N.group.X.hom s))
  have hgG : SmoothOfRelativeDimension g G.X.hom :=
    MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension g) _ s
      (N.smoothOfRelativeDimension hg)
  let : Smooth G.X.hom := hgG.smooth
  have huGeom : IsUnit (ℓ : k) := by
    simpa using (hunit.map (residue V)).map (algebraMap (ResidueField V) k)
  let B' := (baseChange (Spec.algebraMap K L)).obj B
  have hgB' : B'.HasRelativeDimension g :=
    hasRelativeDimension_baseChange B g hg (Spec.algebraMap K L)
  have hgrowth (ν : ℕ) : (ℓ ^ ν) ^ (2 * g) ≤
      Nat.card (Level G.toGrp (Over.mk (𝟙 _)) (ℓ ^ ν)) := by
    let n := ℓ ^ ν
    have hn : 0 < n := Nat.pow_pos hℓ.pos
    have hnV : IsUnit (n : V) := by simpa only [n, Nat.cast_pow] using hunit.pow ν
    have hnL : IsUnit (n : L) := by simpa only [map_natCast] using hnV.map (algebraMap V L)
    have hnΓ : IsUnit (n : Γ(Spec (.of L), ⊤)) := by
      simpa using hnL.map (Scheme.ΓSpecIso (.of L)).inv.hom
    have hcount := (Tate.geometricTorsionRank _ B' g hgB' n hn hnΓ _
      (Spec.algebraMap L (AlgebraicClosure L))).2
    let : Finite (Level G.toGrp (Over.mk (𝟙 _)) n) := finite_fieldLevel G n (by
      simpa only [n, Nat.cast_pow] using huGeom.pow ν)
    obtain ⟨e⟩ := nonempty_geometricTorsion_specialization N hmax n hn hnV (hrat ν)
    rw [← hcount]
    exact Nat.card_le_card_of_injective e e.injective
  obtain ⟨J, i, hi, hJ⟩ :=
    exists_proper_identity_of_primePowerTorsion chevalley G hgG hℓ.one_lt huGeom hgrowth
  exact abelianReduction V K B N J i hi hJ

/-- If every `ℓ`-power torsion point of an abelian variety becomes rational over the
fraction field of a strictly Henselian discrete valuation ring with the same uniformizer
and separable residue extension, then its Néron model is proper with geometrically
connected fibres. -/
theorem strictHenselianRationalTorsionGoodReduction :
    StrictHenselianRationalTorsionGoodReductionStatement.{u} :=
  strictHenselianRationalTorsionGoodReduction_of_commutativeChevalley commutativeChevalley

end Langlands.AbelianScheme

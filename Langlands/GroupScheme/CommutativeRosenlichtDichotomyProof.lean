import Langlands.GroupScheme.CommutativeRosenlichtDichotomyStatement
import Langlands.GroupScheme.DivisorOrbitPoint
import Langlands.GroupScheme.RationalFixedStabilizerAffine
import Langlands.AlgebraicGeometry.FiberGeneralization
import Langlands.AlgebraicGeometry.ResidueFieldTrdegStrictDrop
import Langlands.AlgebraicGeometry.SmoothConnectedRelativeDimensionProof
import Langlands.GroupScheme.SmoothConnectedZeroDimensional

/-! # The affine subgroup of a nonproper smooth connected commutative group -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open GroupTranslationChart Langlands.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 3000000 in
/-- A nonproper smooth connected commutative group over an algebraically
closed field has a positive-dimensional smooth connected affine closed subgroup. -/
theorem commutativeRosenlichtDichotomy :
    CommutativeRosenlichtDichotomyStatement.{u} := by
  intro k _ _ G hsm hqc hc hp
  let G₀ := G.toGrp
  have : Smooth G₀.X.hom := hsm
  have : QuasiCompact G₀.X.hom := hqc
  have : ConnectedSpace G₀.X.left := hc
  have : IsSeparated G₀.X.hom := fieldSeparated k G₀
  have : GeometricallyConnected G₀.X.hom := group_geometricallyConnected G₀
  have : IsIntegral G₀.X.left := isIntegral_of_smooth_geometricallyConnected G₀.X.hom
  let d := smoothFieldCartierBoundaryCompactification G₀.X.hom
  have : IsIntegral (Over.mk d.val.g).left := d.property.1
  obtain ⟨r⟩ := exists_divisorialTranslationData (k := k) G₀ d hp
  let X := r.target
  let B := r.chart
  have : IsIntegral X.left := r.integral
  have : X.left.IsSeparated := r.separated
  have : LocallyOfFiniteType X.hom := inferInstanceAs (LocallyOfFiniteType r.target.hom)
  obtain ⟨z, x, w, _, hzne, hw, hwx, hOrbit⟩ :=
    exists_divisorOrbitPoint B (divisorialTranslation_invariant (compactificationChart G₀ d.val) r)
  obtain ⟨e, he, hex⟩ := (fixesAt_iff_pointOrbit B x 1).mp ⟨w, hw, hwx⟩
  let U := B.pointOrbitDomain x
  let j := B.pointOrbitInclusion x
  let a := B.pointOrbitMap x
  let c := IsLocalRing.closedPoint k
  have : Nonempty U.left := ⟨e.left c⟩
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (B.pointOrbitInclusion x).left)
  have : IsIntegral U.left := isIntegral_of_isOpenImmersion j.left
  have : IsIntegral B.U.left := isIntegral_of_isOpenImmersion B.toModel.left
  let ξ := genericPoint U.left
  have hsecond : B.pointOrbitLift x ≫ B.domainInclusion B ≫ snd G₀.X X =
      j ≫ toUnit G₀.X ≫ x := by
    rw [← Category.assoc, pointOrbitLift_fac, Category.assoc, pointOrbitPair, lift_snd]
  have hbase : (toUnit G₀.X).left (j.left ξ) = c := Subsingleton.elim (α := PrimeSpectrum k) _ _
  have hclosure : a.left ξ ∈ closure ({z} : Set X.left) := by
    apply hOrbit ((B.pointOrbitLift x).left ξ)
    have h := congrArg (fun f => f.left ξ) hsecond
    simpa only [Over.comp_left, Scheme.Hom.comp_apply, hbase] using h
  have hne : a.left ξ ≠ genericPoint X.left := by
    intro h
    rw [h] at hclosure
    exact hzne (((specializes_iff_mem_closure.mpr hclosure).antisymm
      (genericPoint_specializes z)).eq)
  have htrdeg : Scheme.residueFieldTrdeg X.hom (genericPoint X.left) =
      Scheme.residueFieldTrdeg U.hom ξ := by
    have hm := residueFieldTrdeg_eq_of_fieldOpenImmersion B.U.hom X.hom
      B.toModel.left (Over.w B.toModel) (genericPoint B.U.left)
    have hg := residueFieldTrdeg_eq_of_fieldOpenImmersion B.U.hom G₀.X.hom
      B.toGroup.left (Over.w B.toGroup) (genericPoint B.U.left)
    have hu := residueFieldTrdeg_eq_of_fieldOpenImmersion U.hom G₀.X.hom
      j.left (Over.w j) (genericPoint U.left)
    rw [genericPoint_eq_of_isOpenImmersion] at hm hg hu
    exact hm.trans (hg.symm.trans hu)
  have hlt : Scheme.residueFieldTrdeg X.hom (a.left ξ) < Scheme.residueFieldTrdeg U.hom ξ :=
    htrdeg ▸ residueFieldTrdeg_lt_of_ne_genericPoint X.hom hne
  have hclosed : IsClosed ({e.left c} : Set U.left) :=
    ((pointEquivClosedPoint U.hom) ⟨e.left, Over.w e⟩).property
  have : LocallyOfFiniteType U.hom := inferInstanceAs (LocallyOfFiniteType (B.pointOrbitDomain x).hom)
  obtain ⟨y, hy, hspecializes, hvalue⟩ :=
    FiberGeneralization.exists_specializes_fiber_of_residueFieldTrdeg_lt
      U.hom X.hom a.left (Over.w a) (e.left c) hclosed hlt
  have hex' : a.left (e.left c) = x.left c := congrArg (fun f => f.left c) hex
  obtain ⟨H, i, b, hi, hHs, hHc, hHn, hb, hba⟩ :=
    exists_smoothFixedStabilizer B x e he hex ⟨y, hy, hspecializes, hvalue.trans hex'⟩
  have : Smooth H.X.hom := hHs
  have : ConnectedSpace H.X.left := hHc
  have hAff := isAffineHom_of_fixedTranslation B H i x b hi hb hba
  obtain ⟨n, hn⟩ := smoothConnectedRelativeDimension H.X.left (Spec (CommRingCat.of k))
    H.X.hom hHs hHc
  cases n with
  | zero =>
    have : Etale H.X.hom := (Etale.iff_smoothOfRelativeDimension_zero _).mpr hn
    have : IsIso H.X.hom := isIso_of_connected_etale_section H.X.hom η[H.X].left η[H.X].w
    obtain ⟨p, q, hpq⟩ := hHn.exists_pair_ne
    exact (hpq (H.X.hom.homeomorph.injective (Subsingleton.elim (α := PrimeSpectrum k) _ _))).elim
  | succ n =>
    exact ⟨H, i, n, hi, hAff, hHc, hn⟩

end Langlands.GroupScheme

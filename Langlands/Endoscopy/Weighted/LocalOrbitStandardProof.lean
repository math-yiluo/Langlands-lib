import Langlands.Endoscopy.Weighted.LocalOrbitStandard
import Langlands.Endoscopy.Weighted.LocalStabilizerChartProof
import Langlands.Endoscopy.Weighted.CompactLieMeasureProof
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof
import Langlands.BruhatTits.MaximalProP.AvailableChamberMaximality
import Langlands.Analysis.Local.ModularCharacterTriviality

/-! # Mass one on each largest compact subgroup with fixed orbit data -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology Nonstandard Langlands.Ngo.Nonstandard GeometricLie RationalLie
open scoped CategoryTheory.MonObj RationalLie

universe u v w i j k
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

namespace LieSumData

variable {F : Type u} [Field F] (D : LieSumData.{u,v,w,i,j,k} F)

/-- Restriction to one class allows the centralizer torus to depend on the class. -/
private def atClass (c : D.C) : LieSumData.{u,v,w,i,j,0} F :=
  { D with
    C := Unit
    classes := inferInstance
    point := fun _ => D.point c
    closed := fun _ => D.closed c
    quot := fun _ => D.quot c
    borelQ := fun _ => D.borelQ c
    Y := fun _ => D.Y c }

private def restrictMeasures (c : D.C) (m : D.Measures) : (D.atClass c).Measures where
  dt _ := m.dt c
  haar _ := m.haar c
  right _ := m.right c
  ν _ := m.ν c
  compatible _ := m.compatible c

private theorem measures_eq {m n : D.Measures} (hd : m.dt = n.dt) (hv : m.ν = n.ν) :
    m = n := by
  cases m
  cases n
  congr

private theorem standard_of_classes
    (h : ∀ c : D.C, ∃! m : (D.atClass c).Measures, m.Standard) :
    ∃! m : D.Measures, m.Standard := by
  let m := fun c => (h c).exists.choose
  let n : D.Measures := {
    dt := fun c => (m c).dt ()
    haar := fun c => (m c).haar ()
    right := fun c => (m c).right ()
    ν := fun c => (m c).ν ()
    compatible := fun c => (m c).compatible () }
  have hn : n.Standard := fun c => (h c).exists.choose_spec ()
  refine ⟨n, hn, ?_⟩
  intro p hp
  have he (c : D.C) : @restrictMeasures.{u,v,w,i,j,k} F _ D c p = m c := by
    apply (h c).unique
    · exact fun _ => hp c
    · exact (h c).exists.choose_spec
  apply D.measures_eq
  · exact funext fun c => congrArg (fun m : (D.atClass c).Measures => m.dt ()) (he c)
  · exact funext fun c => congrArg (fun m : (D.atClass c).Measures => m.ν ()) (he c)

end LieSumData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "K" => SeparableClosure F

local instance orbitStdAffineExtension {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K)))

/-- For the given representatives, compact mass one determines both the
stabilizer Haar measures and the compatible measures on the left quotients. -/
theorem localOrbitStandard (C : LocalLevi π ρ S) (e : V ≃ₗ[ℝ] RealCocharacters D)
    (h : Function.Bijective (LeviHeight.eval C.P C.L ρ e))
    (c : C.P.base.support → ℤ) (r : KostantRootMaps C.P.toSplitPinning c)
    (X : ToralPoint D K) (y : RationalLie.Space C.M)
    (O : LocalOrbit C.i y) : LocalOrbitStandardStatement C e h c r X y O := by
  rintro ⟨z, -, hu, _, -, -, -, -, g, hg, -⟩
  apply LieSumData.standard_of_classes
  intro a
  let t := O.A.repr a
  let x := endpoint K C.M y t
  let m := g * t.val⁻¹
  have he : adjoint C.M K m (extend K C.M x).val = adjoint C.M K g (extend K C.M y).val := by
    change (g * t.val⁻¹) • (extend K C.M (endpoint K C.M y t)).val = g • (extend K C.M y).val
    rw [extend_endpoint, mul_smul, inv_smul_smul]
  have hf := full_of_pinning C.P (weylUnitCentralizer _ _) C.weylM z.ξ z.x z.tangent hu
  rw [← hg, ← he] at hf
  obtain ⟨⟨T, j, hm, hj⟩, -⟩ := toralConjugation C.M C.P.torus C.P.inclusion
    x m C.P.isMaximalTorus hf
  have : IsClosedImmersion j.hom.hom.left := hm.2.1
  let : IsAffine T.X.left := isAffine_of_isAffineHom j.hom.hom.left
  let P := C.parabolics.chart 0
  have hi : IsClosedSubgroup C.i := P.inclusion ▸
    P.levi.isClosedSubgroup.comp P.parabolic.isClosedSubgroup
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  let : TopologicalSpace (rationalPoints C.G) := rationalPointTopology F C.G.X
  obtain ⟨f, -⟩ := LocalOrbit.ambient_stabilizer C.i hi x (O.inside a) j hm.2.1 hj (Iso.refl _)
  let : IsTopologicalGroup (rationalPoints C.G) := rationalPoint_isTopologicalGroup F C.G
  let : LocallyCompactSpace (rationalPoints C.G) := rationalPoint_locallyCompactSpace F C.G
  let : SecondCountableTopology (rationalPoints C.G) := rationalPoint_secondCountableTopology F C.G
  let : T2Space (rationalPoints C.G) := rationalPoint_t2Space F C.G
  let : MeasurableSpace (rationalPoints C.G) := borel _
  let : BorelSpace (rationalPoints C.G) := ⟨rfl⟩
  let A := (C.data e h O).atClass a
  have h₂ : T2Space A.G := rationalPoint_t2Space F C.G
  have hr : A.dg.Regular := Measure.regular_haarMeasure (K₀ := compactUnit C.B)
  have hi' : A.dg.IsMulRightInvariant :=
    ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
      (BruhatTits.MaximalProP.rationalPoints_modularCharacter_eq_one C.redG) (groupHaar C.B)
  exact (compactLieMeasure A (LinearEquiv.refl ℤ (geometricCharacters T))
    hm.1 (fun _ => f)).2.1

namespace LocalLieFamily

variable {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)

theorem existsUnique_standard (b : RegularParameter π ρ S) :
    ∃! m : (C.data e U.height (U.orbit b)).Measures, m.Standard := by
  obtain ⟨X, hX⟩ := toralOrbit_surjective S b.val
  exact localOrbitStandard C e U.height U.c U.r X (U.y b) (U.orbit b) (U.represents b X hX)

/-- Change only the measures, simultaneously at all regular parameters. -/
def standardize : LocalLieFamily C e :=
  { U with measures := fun b => (U.existsUnique_standard b).exists.choose }

theorem standardize_standard : U.standardize.Standard :=
  fun b => (U.existsUnique_standard b).exists.choose_spec

theorem standardize_integral (h : U.Integral) : U.standardize.Integral :=
  ⟨h.pinning, h.units⟩

theorem standardize_integral_iff : U.standardize.Integral ↔ U.Integral :=
  ⟨fun h => ⟨h.pinning, h.units⟩, U.standardize_integral⟩

theorem standardize_y : U.standardize.y = U.y := rfl

theorem standardize_orbit : U.standardize.orbit = U.orbit := rfl

theorem standardize_data (b : RegularParameter π ρ S) :
    U.standardize.family.data b = U.family.data b := rfl

theorem standardize_eq (h : U.Standard) : U.standardize = U := by
  have he : U.standardize.measures = U.measures :=
    funext fun b => (U.existsUnique_standard b).unique (U.standardize_standard b) (h b)
  unfold standardize
  rw [show (fun b => (U.existsUnique_standard b).exists.choose) = U.measures from he]

theorem standardize_idempotent : U.standardize.standardize = U.standardize :=
  U.standardize.standardize_eq U.standardize_standard

end LocalLieFamily

end Langlands.Endoscopy.Weighted

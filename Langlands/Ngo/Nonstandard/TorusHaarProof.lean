import Langlands.Ngo.Nonstandard.TorusIntegralModelProof
import Langlands.Ngo.Nonstandard.TorusRealizationProof
import Langlands.Ngo.Nonstandard.TorusMultipleProof
import Langlands.Ngo.Nonstandard.LocalFieldIsogenyProof
import Langlands.Ngo.Nonstandard.ProPPowerProof
import Langlands.Ngo.Nonstandard.HaarPowerProof
import Langlands.GroupScheme.Torus.CharacterBlockKernelGeneration
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Compatible Haar measures on paired local tori -/

open CategoryTheory AlgebraicGeometry MeasureTheory TopologicalSpace
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Ngo.Nonstandard

universe u

private theorem points_nsmul {F : Type u} [Field F]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ U) (n : ℕ)
    (x : rationalPoints T.toGrp) :
    rationalPoints.map (CommGroupScheme.groupHom (n • f)) x =
      rationalPoints.map (CommGroupScheme.groupHom f) x ^ n := by
  simpa only [Finset.sum_const, Finset.prod_const, Finset.card_range] using
    CharacterBlockKernelGeneration.rationalPoints_map_sum (Finset.range n) (fun _ => f) x

private theorem points_comp_power {F : Type u} [Field F]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} {f : T ⟶ U} {g : U ⟶ T} {n : ℕ}
    (h : f ≫ g = n • 𝟙 T) (x : rationalPoints T.toGrp) :
    rationalPoints.map (CommGroupScheme.groupHom g)
      (rationalPoints.map (CommGroupScheme.groupHom f) x) = x ^ n := by
  calc
    _ = rationalPoints.map (CommGroupScheme.groupHom (f ≫ g)) x := (comp_groupHom_comp x f g).symm
    _ = x ^ n := by
      rw [h, points_nsmul]
      exact congrArg (fun y : rationalPoints T.toGrp => y ^ n) (Category.comp_id x)

/-- Each Haar measure on one torus has a unique partner on the other, independently
of the chosen representative with prime-to-residue-characteristic multiplier. -/
theorem torusHaar {A B : BasedDatum} (ψ : Isogeny A B) {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [IsAffine U.X.left]
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U) :
    TorusHaarStatement ψ e d := by
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  let : TopologicalSpace (rationalPoints U.toGrp) := rationalPointTopology F U.X
  let : MeasurableSpace (rationalPoints T.toGrp) := borel (rationalPoints T.toGrp)
  let : MeasurableSpace (rationalPoints U.toGrp) := borel (rationalPoints U.toGrp)
  intro hT hU hp hc
  have : Smooth T.toGrp.X.hom := hT.smooth
  have : Smooth U.toGrp.X.hom := hU.smooth
  let : BorelSpace (rationalPoints T.toGrp) := ⟨rfl⟩
  let : BorelSpace (rationalPoints U.toGrp) := ⟨rfl⟩
  let : IsTopologicalGroup (rationalPoints T.toGrp) := rationalPoint_isTopologicalGroup F T.toGrp
  let : IsTopologicalGroup (rationalPoints U.toGrp) := rationalPoint_isTopologicalGroup F U.toGrp
  let : T2Space (rationalPoints T.toGrp) := rationalPoint_t2Space F T.toGrp
  let : T2Space (rationalPoints U.toGrp) := rationalPoint_t2Space F U.toGrp
  let : LocallyCompactSpace (rationalPoints T.toGrp) := rationalPoint_locallyCompactSpace F T.toGrp
  let : LocallyCompactSpace (rationalPoints U.toGrp) := rationalPoint_locallyCompactSpace F U.toGrp
  let : SecondCountableTopology (rationalPoints T.toGrp) :=
    rationalPoint_secondCountableTopology F T.toGrp
  let : SecondCountableTopology (rationalPoints U.toGrp) :=
    rationalPoint_secondCountableTopology F U.toGrp
  obtain ⟨M⟩ := torusIntegralModel F U hU
  have power (k : ℕ) (hk : (ringChar 𝓀[F]).Coprime k) :
      IsLocalPowerAutomorphism (rationalPoints U.toGrp) k := by
    have hV := M.localField_isProP_congruenceSubgroupAt 1
    exact ⟨M.localFieldCongruenceOpenSubgroup 1, isCompact_iff_compactSpace.mpr hV.compactSpace,
      proPPower _ _ k hV hk⟩
  have cont (a : T ⟶ U) : Continuous (rationalPoints.map (CommGroupScheme.groupHom a)) :=
    continuous_rationalPointMap F (CommGroupScheme.groupHom a).hom.hom
  have compare (n : ℕ) (f : T ⟶ U) (hn : (ringChar 𝓀[F]).Coprime n)
      (hf : RepresentsMultiple e d ψ.pull n f) (mu : pointMeasure T) (nu : pointMeasure U) :
      PairedHaar ψ e d mu nu ↔ MatchesHaar (rationalPoints.map (CommGroupScheme.groupHom f)) mu nu := by
    constructor
    · rintro ⟨m, a, hm, ha, hmatch⟩
      have heq (x : rationalPoints T.toGrp) : rationalPoints.map (CommGroupScheme.groupHom a) x ^ n =
          rationalPoints.map (CommGroupScheme.groupHom f) x ^ m := by
        rw [← points_nsmul, ← points_nsmul, torusMultiple ψ e d hT hU m n a f ha hf]
      exact (haarPower _ _ n m (cont a) (cont f) (power n hn) (power m hm) heq mu nu).mp hmatch
    · exact fun hmatch => ⟨n, f, hn, hf, hmatch⟩
  obtain ⟨n, f, g, hn, hf, _, hfg, hgf⟩ :=
    torusRealization ψ (ringChar 𝓀[F]) e d hT hU hp hc
  have hiso := (localFieldIsogeny F (CommGroupScheme.groupHom f) (CommGroupScheme.groupHom g) (n ^ 2)
    (torusIntegralModel F T hT) ⟨M⟩ (hn.pow_right 2) (points_comp_power hfg)
    (points_comp_power hgf)).1
  obtain ⟨left, right, _⟩ := haarTransport _ hiso
  refine ⟨?_, ?_, compare⟩
  · intro mu hmu
    obtain ⟨nu, hnu, unique⟩ := left mu hmu
    exact ⟨nu, (compare n f hn hf mu nu).mpr hnu,
      fun v hv => unique v ((compare n f hn hf mu v).mp hv)⟩
  · intro nu hnu
    obtain ⟨mu, hmu, unique⟩ := right nu hnu
    exact ⟨mu, (compare n f hn hf mu nu).mpr hmu,
      fun v hv => unique v ((compare n f hn hf v nu).mp hv)⟩

end Langlands.Ngo.Nonstandard

import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceInvariantFourierWeylSumProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisInputs
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceWavePacketFourier
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardLeviPointConjugacy
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSynthesisIsometry
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierFiberTransportProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardAssociationCount
import Langlands.GroupScheme.Rational.SemistandardSpectralDynamicCoverageProof
import Langlands.Group.GL.LeviCentralQuotientMeasure

/-! # Waldspurger VII.2.5 at the source compact from VII.2.1, VII.2.3 and Weyl coverage -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel
open Langlands.BruhatTits.SpecialCompact (SpecialCompactProperties)
open Langlands.Plancherel.WaldspurgerSourceNormalization (IsSourceCompactAt)

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.SourceSynthesisInverse

open GlobalSynthesis GlobalForm Association WavePacketPairing SynthesisInverse
open InvariantComparison (Representatives)
open WeylOrbits (weylElement)

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

variable (hG : IsConnectedReductive G)
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  [∀ t, IsAffine (T t).X.left]
  (a : ∀ t, (T t).toGrp ⟶ (chosenLeviModel t).scheme)
  (ha : ∀ t, IsSplitComponent (a t))
  [∀ t, ((chosenLeviModel t).splitCenter (a t)).Normal]
  [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, MeasurableSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  (mu : ∀ t, Measure (levi t ⧸ (chosenLeviModel t).splitCenter (a t)))
  [∀ t, (mu t).IsHaarMeasure] [∀ t, (mu t).IsInvInvariant]
  (d : ∀ t : SemistandardSpectralIndex i, CompactData t)
  (hindex : ∀ t, (RenardCartan.splitValuationImage (a t)).FiniteIndex)
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
  (Q : ∀ theta : RationalSemistandardTheta.{u, uV} a ha mu,
    OrbitPacketData (C.presentation theta.1)
      (orbitRepresentative (chosenLeviModel theta.1) (a theta.1) (ha theta.1)
        (mu theta.1) theta.2))
  {nu : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i nu ∅) (K : Subgroup (rationalPoints G)))
  {N : ℕ} [Nonempty (Fin N)] (rho : MatrixRepresentation G (Fin N))

set_option hygiene false in
set_option quotPrecheck false in
local notation "Invariant" => rationalSemistandardThetaInvariantSections C
set_option hygiene false in
set_option quotPrecheck false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "component" => rationalSemistandardThetaComponent a ha mu d

section OrbitWeylSum

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, (mu t).IsInvInvariant] [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))] in
/-- The retained classes from a full index to itself are its Weyl orbit stabilizer. -/
theorem card_orbitWeylTransporters_self (t : Theta) (hM : torusCentralizer i ≤ t.1.levi) :
    Nat.card (OrbitWeylTransporters a ha mu t t hM) =
      Nat.card (WeylOrbitStabilizer a ha mu t hM) :=
  Nat.card_congr (orbitWeylTransportersEquiv a ha mu t t hM)

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, (mu t).IsInvInvariant] [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))] in
/-- A retained class from `t` to `t'` makes the two full indices associated. -/
theorem associated_of_orbitWeylTransporters {t t' : Theta} {hM : torusCentralizer i ≤ t.1.levi}
    (w : OrbitWeylTransporters a ha mu t t' hM) : Associated a ha mu t t' := by
  let x := orbitWeylTransportersEquiv a ha mu t t' hM w
  have hx : WeylTransports a ha mu x.val.out.val t t' :=
    (quotientWeylTransports_mk a ha mu t t' hM x.val.out).mp
      (by rw [Quotient.out_eq]; exact x.property)
  exact ⟨_, hx⟩

end OrbitWeylSum

section Assembly

variable (hi : IsMaximalSplitTorus i) (hfin : SemistandardSpectralFiberFinitenessStatement.{u})
  (hnu : IsGenericCocharacter i nu)
  (hspecial : SpecialCompactProperties F i nu (K : Subgroup (rationalPoints G)))
  (hd : ∀ t, (d t).compact = K) (hQ : ∀ theta, (Q theta).compact = K)
  (hmem : SchwartzMembershipStatement hG a ha mu d C.presentation hindex Q K hK hK hPK rho)
  (hsw : SquareIntegrableWeight (RationalDynamicSource.ambientHaar K hK)
    (rationalXi hK hPK) (rationalHeight (F := F) rho))
  (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p)
  (hT : ∀ (p : SemistandardSpectralIndex i)
    (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
    IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter (a p))
      ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) A.obj.representation (mu p) →
    HasTemperedCoefficients (rationalXi hK hPK) (rationalHeight (F := F) rho)
      ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj A.obj).representation)

set_option hygiene false in
local notation "kappa" => invariantSynthesis hG a ha mu d C.presentation hindex Q K hK C hi hfin
  hK hPK rho hmem hnu hspecial hd hQ
set_option hygiene false in
local notation "Fourier" => (
  letI := sourceHaar_isMulRightInvariant hG hK
  rationalSemistandardFourierFamily hG hi hnu hK hPK rho hsw a ha mu d hdelta hT)
set_option hygiene false in
local notation "hmemC" => SynthesisIsometry.componentSchwartzMembership_of_schwartzMembership
  hG a ha mu d hindex C Q hK hPK rho hi hfin hnu hspecial hd hQ hmem
set_option hygiene false in
local notation "fPacket" => schwartzPacket hG a ha mu d C.presentation hindex Q hK hPK rho hmemC

/-- Evaluation of a finite sum in the Schwartz space is the finite sum of the evaluations. -/
theorem coe_finset_sum {J : Type*} (s : Finset J) (f : J → RationalSchwartzSpace hK hPK rho) :
    ((∑ x ∈ s, f x : RationalSchwartzSpace hK hPK rho) : rationalPoints G → ℂ) =
      ∑ x ∈ s, (f x : rationalPoints G → ℂ) :=
  map_sum (AddMonoidHom.mk' (fun f : RationalSchwartzSpace hK hPK rho => (f : rationalPoints G → ℂ))
    (fun _ _ => rfl)) f s

omit [∀ t, (mu t).IsInvInvariant] in
/-- `κ(ψ)` is the finite weighted sum of the Schwartz packets of the components of `ψ`. -/
theorem invariantSynthesis_eq_sum (psi : Invariant) :
    kappa psi = ∑ θ ∈ psi.val.property.2.toFinset,
      (sourceWeight hG C.presentation K hK θ.1 : ℂ) • fPacket θ (component θ psi.val) := by
  ext g
  rw [invariantSynthesis_apply, weightedSynthesis_eq_sum, coe_finset_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, Space.coe_smul, schwartzPacket_apply]

/-- Every component of the Fourier family of `κ(ψ)` is the weighted sum of the
same components of the Fourier families of the packets of `ψ`. -/
theorem fourier_invariantSynthesis_apply (psi : Invariant) (t : Theta)
    (A : Representatives a ha mu t) :
    Fourier (kappa psi) t A = ∑ θ ∈ psi.val.property.2.toFinset,
      (sourceWeight hG C.presentation K hK θ.1 : ℂ) • Fourier (fPacket θ (component θ psi.val)) t A := by
  rw [invariantSynthesis_eq_sum, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply]

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, (mu t).IsInvInvariant] [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))] in
/-- Associated full indices have the same association class. -/
theorem associatedIndices_eq_of_associated {t θ : Theta} (h : Associated a ha mu t θ) :
    associatedIndices a ha mu θ = associatedIndices a ha mu t := by
  ext θ'
  exact ⟨fun h' => (associationSetoid a ha mu).iseqv.trans h h',
    fun h' => (associationSetoid a ha mu).iseqv.trans ((associationSetoid a ha mu).iseqv.symm h) h'⟩

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, (mu t).IsInvInvariant] in
include hi hfin in
/-- The weight of the synthesis, the scale of VII.2.1, the Weyl orbit
stabilizer and the association class of a full index multiply to one. -/
theorem sourceWeight_mul_sourceWeylScale_mul_card (θ : Theta) :
    sourceWeight hG C.presentation K hK θ.1 * sourceWeylScale hG C.presentation hK θ.1 *
        (Nat.card (WeylOrbitStabilizer a ha mu θ (C.centralizer_le θ.1)) : ℝ) *
          (Nat.card (associatedIndices a ha mu θ) : ℝ) = 1 := by
  have h := card_association_mul_unquotientedWeight hG hi semistandardSpectralDynamicCoverage
    a ha mu θ (C.centralizer_le θ.1) (C.presentation θ.1) K hK hfin
  have hc := SourceConstants.cReal_pos (C.presentation θ.1) K hK hi
  have hg := SourceConstants.gammaReal_pos (C.presentation θ.1) K hK
  have hS : (Nat.card (WeylOrbitStabilizer a ha mu θ (C.centralizer_le θ.1)) : ℝ) ≠ 0 := by
    exact_mod_cast (card_weylOrbitStabilizer_pos a ha mu hG hi θ (C.centralizer_le θ.1)).ne'
  unfold associationWeight at h
  unfold sourceWeight sourceWeylScale
  calc _ = ((Nat.card (associatedIndices a ha mu θ) : ℝ) *
        SourceConstants.unquotientedWeight (C.presentation θ.1) K hK) *
        (SourceConstants.gammaReal (C.presentation θ.1) K hK *
          SourceConstants.cReal (C.presentation θ.1) K hK ^ 2) *
        (Nat.card (WeylOrbitStabilizer a ha mu θ (C.centralizer_le θ.1)) : ℝ) := by ring
    _ = 1 := by
      have hc' := hc.ne'
      have hg' := hg.ne'
      rw [h]
      field_simp

variable (hcov : ∀ f : RationalSchwartzSpace hK hPK rho, IsWeylInvariant C (Fourier f))
  (hsum : ∀ (psi : Invariant) (θ : Theta)
    (O : OrbitClass (chosenLeviModel θ.1) (a θ.1) (ha θ.1) (mu θ.1)),
      letI := hG.finite_relativeWeylGroup i hi
      Fourier (fPacket θ (component θ psi.val)) ⟨θ.1, O⟩ =
        (sourceWeylScale hG C.presentation hK θ.1 : ℂ) •
          orbitWeylSum a ha mu θ ⟨θ.1, O⟩ (C.centralizer_le θ.1) (fun _ => psi.val.val ⟨θ.1, O⟩))
  (hvan : ∀ (θ : Theta) (v : rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d θ)
    (t : Theta), ¬ LevisConjugate θ.1 t.1 → Fourier (fPacket θ v) t = 0)
  (hW : SemistandardWeylConjugacyCoverageStatement.{u})

include hcov hsum in
/-- For a lift `n` from `t` to the parabolic of `θ`, VII.1.4 (covariance of the
Fourier family), invariance of `ψ` and VII.2.1 at the transported index give the
component of the packet of `ψ[θ]` at `t`. -/
theorem fourier_packet_eq_of_lift (psi : Invariant) (θ t : Theta) (n : C.Lift t θ.1)
    (A : Representatives a ha mu t) :
    Fourier (fPacket θ (component θ psi.val)) t A =
      (sourceWeylScale hG C.presentation hK θ.1 : ℂ) •
        Nat.card (OrbitWeylTransporters a ha mu θ (C.target t θ.1 n) (C.centralizer_le θ.1)) •
          psi.val.val t A := by
  let _ := hG.finite_relativeWeylGroup i hi
  apply (C.fiberComparison_bijective t θ.1 n A).1
  have hF := hcov (fPacket θ (component θ psi.val)) t θ.1 n A
  have hpsi := (show IsWeylInvariant C psi.val.val from psi.property) t θ.1 n A
  have key : ∀ t'' : Theta, t''.1 = θ.1 →
      Fourier (fPacket θ (component θ psi.val)) t'' =
        (sourceWeylScale hG C.presentation hK θ.1 : ℂ) •
          orbitWeylSum a ha mu θ t'' (C.centralizer_le θ.1) (fun _ => psi.val.val t'') := by
    rintro ⟨q, O⟩ (rfl : q = θ.1)
    exact hsum psi θ O
  have hS := key (C.target t θ.1 n) rfl
  rw [← hF, hS, WavePacketPairing.orbitWeylSum_const, map_smul, map_nsmul, ← hpsi]
  all_goals rfl

include hcov hsum in
/-- At an associated index the packet of `ψ[θ]` contributes the Weyl orbit
stabilizer of `θ` times the scale of VII.2.1. -/
theorem fourier_packet_eq_of_associated (psi : Invariant) (θ t : Theta)
    (hA : Associated a ha mu t θ) (A : Representatives a ha mu t) :
    Fourier (fPacket θ (component θ psi.val)) t A =
      (sourceWeylScale hG C.presentation hK θ.1 : ℂ) •
        Nat.card (WeylOrbitStabilizer a ha mu θ (C.centralizer_le θ.1)) • psi.val.val t A := by
  obtain ⟨w, hw⟩ := hA
  obtain ⟨n, hn⟩ := C.exists_lift t θ.1 w (hw.levi_eq (C.centralizer_le t.1))
  have hv : WeylTransports a ha mu w t (C.target t θ.1 n) := by
    rw [← hn]
    exact C.target_transports t θ.1 n
  have htarget : θ = C.target t θ.1 n := hw.eq_of_same_parabolic hv (C.centralizer_le t.1) rfl
  have hk : ∀ t'' : Theta, θ = t'' →
      Nat.card (OrbitWeylTransporters a ha mu θ t'' (C.centralizer_le θ.1)) =
        Nat.card (WeylOrbitStabilizer a ha mu θ (C.centralizer_le θ.1)) := by
    rintro _ rfl
    exact card_orbitWeylTransporters_self a ha mu θ (C.centralizer_le θ.1)
  rw [fourier_packet_eq_of_lift hG a ha mu d hindex C Q hK hPK rho hi hfin hnu hspecial hd hQ hmem
    hsw hdelta hT hcov hsum psi θ t n A, hk _ htarget]

include hcov hsum hvan hW in
/-- At a full index not associated to `θ`, the packet of `ψ[θ]` has zero
Fourier component: by VII.2.3 when the Levis are not conjugate, and otherwise
because no Weyl class carries `θ` to the transported index. -/
theorem fourier_packet_eq_zero_of_not_associated (psi : Invariant) (θ t : Theta)
    (hA : ¬ Associated a ha mu t θ) (A : Representatives a ha mu t) :
    Fourier (fPacket θ (component θ psi.val)) t A = 0 := by
  by_cases hL : LevisConjugate θ.1 t.1
  · have hrc : t.1.levi.IsRationallyConjugate θ.1.levi :=
      (isRationallyConjugate_of_levisConjugate hL).symm
    obtain ⟨q⟩ := hW F G hG S i hi t.1.toLevi θ.1.toLevi (C.centralizer_le t.1) hrc
    obtain ⟨n, -⟩ := C.exists_lift t θ.1 q.out.val q.out.property
    have hE : IsEmpty (OrbitWeylTransporters a ha mu θ (C.target t θ.1 n) (C.centralizer_le θ.1)) := by
      refine ⟨fun w => hA ?_⟩
      have h1 := associated_of_orbitWeylTransporters a ha mu w
      have h2 : Associated a ha mu t (C.target t θ.1 n) := ⟨_, C.target_transports t θ.1 n⟩
      exact (associationSetoid a ha mu).iseqv.trans h2 ((associationSetoid a ha mu).iseqv.symm h1)
    rw [fourier_packet_eq_of_lift hG a ha mu d hindex C Q hK hPK rho hi hfin hnu hspecial hd hQ hmem
      hsw hdelta hT hcov hsum psi θ t n A, Nat.card_of_isEmpty, zero_nsmul, smul_zero]
  · exact congrFun (hvan θ (component θ psi.val) t hL) A

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, (mu t).IsInvInvariant] in
/-- By invariance, a family nonzero at one inducing object of `t` is nonzero
at every index associated to `t`. -/
theorem ne_zero_of_associated (psi : Invariant) {t θ : Theta} (A : Representatives a ha mu t)
    (hpsi : psi.val.val t A ≠ 0) (hA : Associated a ha mu t θ) : psi.val.val θ ≠ 0 := by
  obtain ⟨w, hw⟩ := hA
  obtain ⟨n, hn⟩ := C.exists_lift t θ.1 w (hw.levi_eq (C.centralizer_le t.1))
  have hv : WeylTransports a ha mu w t (C.target t θ.1 n) := by
    rw [← hn]
    exact C.target_transports t θ.1 n
  have htarget : θ = C.target t θ.1 n := hw.eq_of_same_parabolic hv (C.centralizer_le t.1) rfl
  intro h0
  have h0' : psi.val.val (C.target t θ.1 n) = 0 := by
    rw [← htarget]
    exact h0
  have hinv := (show IsWeylInvariant C psi.val.val from psi.property) t θ.1 n A
  rw [h0'] at hinv
  apply hpsi
  apply (C.fiberComparison_bijective t θ.1 n A).1
  exact hinv.symm.trans (map_zero _).symm

include hcov hsum hvan hW in
/-- **Théorème VII.2.5**, second assertion, at the source compact, from VII.2.1
for invariant families, VII.2.3 and Weyl conjugacy of conjugate semistandard
Levis: the Fourier family of `κ(ψ)` is `ψ`. -/
theorem fourier_invariantSynthesis_eq (psi : Invariant) (t : Theta)
    (A : Representatives a ha mu t) :
    Fourier (kappa psi) t A = psi.val.val t A := by
  classical
  have hterm : ∀ θ : Theta, (sourceWeight hG C.presentation K hK θ.1 : ℂ) •
      Fourier (fPacket θ (component θ psi.val)) t A =
        (if Associated a ha mu t θ then ((Nat.card (associatedIndices a ha mu θ) : ℂ))⁻¹ else 0) •
          psi.val.val t A := by
    intro θ
    split_ifs with hA
    · rw [fourier_packet_eq_of_associated hG a ha mu d hindex C Q hK hPK rho hi hfin hnu hspecial hd
        hQ hmem hsw hdelta hT hcov hsum psi θ t hA A, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        smul_smul]
      congr 1
      apply eq_inv_of_mul_eq_one_left
      exact_mod_cast sourceWeight_mul_sourceWeylScale_mul_card hG a ha mu d C hK hi hfin θ
    · rw [fourier_packet_eq_zero_of_not_associated hG a ha mu d hindex C Q hK hPK rho hi hfin hnu
        hspecial hd hQ hmem hsw hdelta hT hcov hsum hvan hW psi θ t hA A, smul_zero, zero_smul]
  rw [fourier_invariantSynthesis_apply hG a ha mu d hindex C Q hK hPK rho hi hfin hnu hspecial hd hQ
    hmem hsw hdelta hT psi t A, Finset.sum_congr rfl (fun θ _ => hterm θ), ← Finset.sum_smul]
  by_cases hpsi : psi.val.val t A = 0
  · rw [hpsi, smul_zero]
  set s := psi.val.property.2.toFinset with hs
  have hsub : ∀ θ, Associated a ha mu t θ → θ ∈ s := fun θ hθ =>
    (Set.Finite.mem_toFinset _).mpr (ne_zero_of_associated hG a ha mu d C psi A hpsi hθ)
  have hset : ((s.filter fun θ => Associated a ha mu t θ : Finset Theta) : Set Theta) =
      associatedIndices a ha mu t := by
    ext θ
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub θ h, h⟩⟩
  have hcard : Nat.card (associatedIndices a ha mu t) =
      (s.filter fun θ => Associated a ha mu t θ).card := by
    rw [← hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hne : (s.filter fun θ => Associated a ha mu t θ).card ≠ 0 :=
    Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr
      ⟨hsub t ((associationSetoid a ha mu).iseqv.refl t), (associationSetoid a ha mu).iseqv.refl t⟩)
  have hcoef : (∑ θ ∈ s, if Associated a ha mu t θ then
      ((Nat.card (associatedIndices a ha mu θ) : ℂ))⁻¹ else 0) = 1 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_congr rfl (g := fun _ => ((Nat.card (associatedIndices a ha mu t) : ℂ))⁻¹)
        (fun θ hθ => by rw [associatedIndices_eq_of_associated a ha mu (Finset.mem_filter.mp hθ).2]),
      Finset.sum_const, nsmul_eq_mul, hcard]
    exact mul_inv_cancel₀ (by exact_mod_cast hne)
  rw [hcoef, one_smul]

end Assembly

set_option maxRecDepth 4096 in
/-- **Théorème VII.2.5**, second assertion, at the source compact, assuming
Proposition VII.2.1 for the components of invariant families, Corollaire VII.2.3
and the Weyl conjugacy of rationally conjugate semistandard Levis. Lemma VII.1.4
(covariance of the Fourier family) and the association count of Remark VII.2.4
are proved in the Library and are used here. -/
theorem rationalSourceSynthesisInverse_of_inputs
    (h1 : RationalSourceInvariantFourierWeylSumStatement.{u, uV})
    (h2 : RationalSourceComponentVanishingStatement.{u, uV})
    (hW : SemistandardWeylConjugacyCoverageStatement.{u}) :
    RationalSourceSynthesisInverseStatement.{u, uV} := by
  intro F _ _ _ _ G _ _ hG S i _ ν _ K hK hPK hvertex N _ ρ hρ T _ a ha _ _ _ _ mu _ _ d hdK hmu
    hindex C Q hQK hi hfin hnu hspecial hd hQ hmem hsw hdelta hT hsource hhaar hnn hdense psi t A
  let hmemC := SynthesisIsometry.componentSchwartzMembership_of_schwartzMembership
    hG a ha mu d hindex C Q hK hPK ρ hi hfin hnu hspecial hd hQ hmem
  let _ := SynthesisInverse.sourceHaar_isMulRightInvariant hG hK
  let : SecondCountableTopology (rationalPoints G) := rationalPoint_secondCountableTopology F G
  let : (RationalDynamicSource.ambientHaar K hK).IsInvInvariant :=
    Langlands.isInvInvariant_of_isMulRightInvariant _
  have hnorm : SourceMeasure.IntrinsicQuotientNormalization a mu d := fun p => by
    rw [hd p]
    exact hhaar p
  have hcovS := rationalSemistandardFourierCovariance_of_fiberTransport (hi := hi) (hnu := hnu)
    (hsw := hsw) (hT := hT) (C := C)
    (h := rationalSemistandardFourierFiberTransport a ha mu d hdelta C)
  exact fourier_invariantSynthesis_eq hG a ha mu d hindex C Q hK hPK ρ hi hfin hnu hspecial hd hQ
    hmem hsw hdelta hT (fun f => (isWeylInvariant_iff C _).mpr (hcovS hnorm f))
    (fun psi θ O => h1 F G hG S i hi ν hnu K hK hPK hvertex hsource N ρ hρ T a ha mu d hdK hmu
      hindex C Q hQK hmemC hsw hdelta hT psi θ O)
    (h2 F G hG S i hi ν hnu K hK hPK hvertex hsource N ρ hρ T a ha mu d hdK hmu hindex
      C.presentation Q hQK hnn hdense hmemC hsw hdelta hT ⟨hspecial, hd, hQ⟩)
    hW psi t A

end Langlands.HarishChandraSchwartz.RationalSemistandard.SourceSynthesisInverse

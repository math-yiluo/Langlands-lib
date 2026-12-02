import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardProperFourier
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardProperOrbitSymmetry
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Symmetries of the proper Fourier synthesis in VIII.2.2 -/

noncomputable section

set_option maxRecDepth 2048
set_option maxHeartbeats 400000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ComplexConjugate
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.GlobalSynthesis

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

local instance properSynthesisCompactOpen : Nonempty (CompactOpenSubgroup (rationalPoints G)) :=
  ⟨Langlands.BruhatTits.rationalPointCompactOpenSubgroup F G⟩

local instance properSynthesisParabolicLC (p : SemistandardSpectralIndex i) :
    LocallyCompactSpace (parabolic p) := (isClosed_parabolic p).locallyCompactSpace

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  {nu : cocharacterLattice S} (hnu : IsGenericCocharacter i nu)
  {K : OpenSubgroup (rationalPoints G)} (hKc : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i nu ∅) (K : Subgroup (rationalPoints G)))
  {N : ℕ} [Nonempty (Fin N)] (rho : MatrixRepresentation G (Fin N))

set_option hygiene false in
local notation "C" => RationalSchwartzSpace hKc hPK rho
set_option hygiene false in
local notation "leftTranslate" =>
  Space.translate (rationalTranslationWeights K.isOpen hKc hPK rho) 1
set_option hygiene false in
local notation "checkC" =>
  Space.check (rationalXi_inv hG hi hnu K.isOpen hKc hPK) (rationalHeight_inv rho)

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  [∀ t, IsAffine (T t).X.left]
  (a : ∀ t, (T t).toGrp ⟶ (chosenLeviModel t).scheme)
  (ha : ∀ t, IsSplitComponent (a t))
  [∀ t, ((chosenLeviModel t).splitCenter (a t)).Normal]
  [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, MeasurableSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  (muM : ∀ t, Measure (levi t ⧸ (chosenLeviModel t).splitCenter (a t)))
  [∀ t, (muM t).IsHaarMeasure] [∀ t, (muM t).IsInvInvariant]
  (d : ∀ t : SemistandardSpectralIndex i, CompactData t)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha muM
set_option hygiene false in
local notation "Orb(" p ")" =>
  OrbitClass.{u, uV} (chosenLeviModel (p)) (a (p)) (ha (p)) (muM (p))
set_option hygiene false in
local notation "Rep(" p ")" => IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi (p))
set_option hygiene false in
local notation "SquareInt(" p "," A ")" => IsSquareIntegrableModCentralSubgroup
  ((chosenLeviModel (p)).splitCenter (a (p)))
  ((chosenLeviModel (p)).splitCenter_le_center (a (p)) (ha (p))) (A).obj.representation (muM (p))
set_option hygiene false in
local notation "model(" t ")" => chosenLeviModel (t : Theta).1
set_option hygiene false in
local notation "center(" t ")" => (model(t)).splitCenter (a (t : Theta).1)
set_option hygiene false in
local notation "central(" t ")" => (model(t)).splitCenter_le_center (a (t : Theta).1) (ha (t : Theta).1)
set_option hygiene false in
local notation "rep(" t ")" =>
  orbitRepresentative (model(t)) (a (t : Theta).1) (ha (t : Theta).1) (muM (t : Theta).1) (t : Theta).2
set_option hygiene false in
local notation "sq(" t ")" =>
  orbitRepresentative_isSquareIntegrable (model(t)) (a (t : Theta).1) (ha (t : Theta).1)
    (muM (t : Theta).1) (t : Theta).2
set_option hygiene false in
local notation "sqAt(" t "," A ")" =>
  unitaryOrbitRepresentative_isDiscreteSeries (model(t)).normCharacters (rep(t))
    (center(t)) (central(t)) (muM (t : Theta).1) (sq(t)) (A)

variable (rs : ∀ t : SemistandardSpectralIndex i, CocharacterPresentation hG t)
  (hindex : ∀ t, (RenardCartan.splitValuationImage (a t)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (rs t.1) (rep(t)))
  (K0 : OpenSubgroup (rationalPoints G)) (hK0 : IsCompact (K0 : Set (rationalPoints G)))
  {muG : Measure (rationalPoints G)} [muG.IsMulLeftInvariant] [muG.IsMulRightInvariant]
  (hsw : SquareIntegrableWeight muG (rationalXi hKc hPK) (rationalHeight (F := F) rho))
  (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p)
  (hT : ∀ (p : SemistandardSpectralIndex i) (A : Rep(p)), SquareInt(p,A) →
    HasTemperedCoefficients (rationalXi hKc hPK) (rationalHeight (F := F) rho)
      ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj A.obj).representation)

set_option hygiene false in
local notation "SmoothSections" => rationalSemistandardThetaSmoothSections.{u, uV} a ha muM d
set_option hygiene false in
local notation "component" => rationalSemistandardThetaComponentSpace.{u, uV} a ha muM d
set_option hygiene false in
local notation "sectionAt" => rationalSemistandardThetaComponent a ha muM d
set_option hygiene false in
local notation "density" => GlobalForm.componentDensity hG a ha muM rs Q
set_option hygiene false in
local notation "measureAt" => componentOrbitMeasure a ha muM hindex
set_option hygiene false in
local notation "degreeAt" => componentFormalDegree a ha muM d
set_option hygiene false in
local notation "pointAt" => componentOrbitPoint a ha muM
set_option hygiene false in
local notation "coefficient(" t ")" =>
  SourcePacket.coefficientMap hG (model(t)) (rs (t : Theta).1) (d (t : Theta).1) (rep(t))
    (center(t)) (central(t)) (muM (t : Theta).1) (sq(t))
set_option hygiene false in
local notation "packet" => componentPacket hG a ha muM d rs hindex Q
set_option hygiene false in
local notation "weight" => sourceWeight hG rs K0 hK0
set_option hygiene false in
local notation "character" => semistandardInducedSchwartzCharacter hKc hPK rho a ha muM d hsw hT
set_option hygiene false in
local notation "fourier" =>
  rationalSemistandardFourierFamily hG hi hnu hKc hPK rho hsw a ha muM d hdelta hT

variable (hsm : ∀ (f : C) (t : Theta), t.1.IsProper → fourier f t ∈ component t)
  (hfs : RationalProperSemistandardFourierFiniteSupportStatement hG hi hnu hKc hPK rho hsw
    a ha muM d hdelta hT)

set_option hygiene false in
local notation "properLift" =>
  rationalSemistandardFourierThetaProperSmoothFamily hG hi hnu hKc hPK rho hsw
    a ha muM d hdelta hT hsm hfs

/-- The actual raw source synthesis applied to the finitely supported proper
Fourier family. -/
def properFourierSynthesis : C →ₗ[ℂ] (rationalPoints G → ℂ) :=
  (weightedSynthesis hG a ha muM d rs hindex Q K0 hK0).comp properLift

set_option hygiene false in
local notation "properSynthesis" =>
  properFourierSynthesis hG hi hnu hKc hPK rho a ha muM d rs hindex Q K0 hK0 hsw hdelta hT hsm hfs

section FourierCoefficients

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal]

set_option hygiene false in
local notation "representativeCoefficient(" t "," A ")" =>
  unitaryOrbitRepresentativeCoefficientMap (decomposition (t : Theta).1)
    (isClosed_radical (t : Theta).1) (isClosed_parabolic (t : Theta).1)
    (d (t : Theta).1).compact (d (t : Theta).1).isCompact (d (t : Theta).1).factorization
    (ambient_modularCharacter hG) (parabolic_modularCharacter hG (model(t)) (rs (t : Theta).1)
      (d (t : Theta).1)) (model(t)).normCharacters (rep(t)) (d (t : Theta).1).projection_continuous (A)

set_option hygiene false in
local notation "fourierCoefficient(" t "," A ")" =>
  rationalSemistandardFourierCoefficientMap hG (t : Theta).1 (d (t : Theta).1) (hdelta (t : Theta).1)
    (A).val.obj (center(t)) (central(t)) (muM (t : Theta).1) (sqAt(t,A))

omit [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, (muM t).IsInvInvariant] in
private theorem representativeCoefficient_eq (t : Theta) (A : ComponentOrbitRepresentative a ha muM t) :
    representativeCoefficient(t,A) = fourierCoefficient(t,A) :=
  rfl

private theorem fullFourierCoefficient_trace (t : Theta)
    (A : ComponentOrbitRepresentative a ha muM t) (f : C) (g : rationalPoints G) :
    representativeCoefficient(t,A) (fourier f t A) g =
      (degreeAt t A : ℂ) * character t.1 A.val (sqAt(t,A)) (leftTranslate g (checkC f)) := by
  have h := rationalSemistandardFourier_trace hG hi hnu hKc hPK rho hsw t.1 (d t.1) (hdelta t.1)
    A.val.obj (center(t)) (central(t)) (muM t.1) (sqAt(t,A)) A.val.property.1
    (hT t.1 A.val (sqAt(t,A))) f g
  rw [representativeCoefficient_eq hG a ha muM d rs hdelta t A, rationalSemistandardFourierFamily_apply]
  exact h

private theorem properFourierCoefficient_trace (t : Theta) (ht : t.1.IsProper)
    (A : ComponentOrbitRepresentative a ha muM t) (f : C) (g : rationalPoints G) :
    coefficient(t) (sectionAt t (properLift f)) (pointAt t A) g =
      (degreeAt t A : ℂ) * character t.1 A.val (sqAt(t,A)) (leftTranslate g (checkC f)) := by
  have hcoeff := congrArg (fun c : LocallyConstant (rationalPoints G) ℂ => c g)
    (SourcePacket.coefficientMap_representative hG (model(t)) (rs t.1) (d t.1)
      (rep(t)) (center(t)) (central(t)) (muM t.1) (sq(t)) (sectionAt t (properLift f)) A)
  have hval := congrFun (rationalSemistandardThetaProperPart_apply_of_mem ht (fourier f)) A
  have htrace := fullFourierCoefficient_trace hG hi hnu hKc hPK rho a ha muM d rs hsw hdelta hT t A f g
  refine hcoeff.trans ?_
  rw [show (sectionAt t (properLift f)).val A = fourier f t A from hval]
  exact htrace

private theorem properFourierComponent_zero (t : Theta) (ht : ¬ t.1.IsProper) (f : C) :
    sectionAt t (properLift f) = 0 := by
  have hcomponent := rationalSemistandardThetaComponent_val a ha muM d t (properLift f)
  have hlift := congrFun (rationalSemistandardFourierThetaProperSmoothFamily_val
    hG hi hnu hKc hPK rho hsw a ha muM d hdelta hT hsm hfs f) t
  have hzero := rationalSemistandardThetaProperPart_apply_of_not_mem
    (show t ∉ rationalSemistandardThetaProper a ha muM from ht) (fourier f)
  exact Subtype.ext (hcomponent.trans (hlift.trans hzero))

end FourierCoefficients

section OrbitIntegral

omit [∀ t, (muM t).IsInvInvariant]

private theorem componentPacket_eq_orbitIntegral (t : Theta) (v : component t)
    (g : rationalPoints G) :
    packet t v g = ∫ omega, density t omega * coefficient(t) v omega g ∂measureAt t :=
  rfl

private theorem componentOrbitIntegrable (t : Theta) (v : component t) (g : rationalPoints G) :
    Integrable (fun omega => density t omega * coefficient(t) v omega g) (measureAt t) := by
  let : CompactSpace (GlobalForm.OrbitPoint a ha muM t) :=
    SourcePacket.sourceOrbit_compactSpace (model(t)) (a t.1) (ha t.1) (muM t.1) (rep(t)) (sq(t))
  have hd : Continuous (density t) :=
    SourceForm.continuous_orbitDensity hG (model(t)) (rs t.1) (rep(t))
      (center(t)) (central(t)) (muM t.1) (sq(t)) (Q t)
  have hc := SourcePacket.continuous_coefficient hG (model(t)) (rs t.1) (d t.1)
    (rep(t)) (center(t)) (central(t)) (muM t.1) (sq(t)) v g
  exact (BoundedContinuousFunction.mkOfCompact ⟨_, hd.mul hc⟩).integrable (measureAt t)

end OrbitIntegral

variable {e : ∀ p : SemistandardSpectralIndex i, Orb(p) ≃ Orb(p)}
  {rel : ∀ p : SemistandardSpectralIndex i, Rep(p) → Rep(p) → Prop}

set_option hygiene false in
local notation "orbitComparison" => ProperOrbitSymmetry a ha muM d hindex hG rs Q e rel

private theorem map_real_mul (L : ℂ →L[ℝ] ℂ) (d : ℝ) (z : ℂ) :
    L ((d : ℂ) * z) = (d : ℂ) * L z := by
  simpa only [Complex.real_smul] using L.map_smul d z

private theorem map_orbit_integrand (L : ℂ →L[ℝ] ℂ)
    {w w' c c' z z' : ℂ} {d d' : ℝ}
    (hw : L (w * c) = w * L c) (hw' : w' = w)
    (hc : c = d * z) (hc' : c' = d' * z') (hd : d = d') (hz : L z = z') :
    L (w * c) = w' * c' := by
  rw [hw, hc, hc', map_real_mul, hw', hd, hz]

private theorem map_integral_transport {Ω Ω' R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {m : Measure Ω} {m' : Measure Ω'} (T : Ω → Ω')
    (L : ℂ →L[ℝ] ℂ) (u : Ω → ℂ) (v : Ω' → ℂ) {a b : ℂ}
    (ha : a = ∫ s, u s ∂m) (hb : b = ∫ s, v s ∂m') (hu : Integrable u m)
    (hT : MeasurePreserving T m m') (hemb : MeasurableEmbedding T) (point : R → Ω)
    (hs : Function.Surjective point) (heq : ∀ r, L (u (point r)) = v (T (point r))) :
    L a = b := by
  have h : ∀ s, L (u s) = v (T s) := by
    intro s
    obtain ⟨r, rfl⟩ := hs s
    exact heq r
  exact (congrArg L ha).trans <| (L.integral_comp_comm hu).symm.trans <|
    (integral_congr_ae (Filter.Eventually.of_forall h)).trans <|
      (hT.integral_comp hemb v).trans hb.symm

set_option hygiene false in
local notation "liftedComponent(" t "," f ")" => sectionAt (t) (properLift (f))
set_option hygiene false in
local notation "liftedPacket(" t "," f "," g ")" => packet (t) (liftedComponent(t,f)) (g)
set_option hygiene false in
local notation "liftedCoefficient(" t "," f "," g ")" =>
  fun omega => coefficient(t) (liftedComponent(t,f)) omega (g)
set_option hygiene false in
local notation "liftedIntegrand(" t "," f "," g ")" =>
  fun omega => density (t) omega * liftedCoefficient(t,f,g) omega

set_option hygiene false in
local notation "sourceIndex" => (⟨p, O⟩ : Theta)
set_option hygiene false in
local notation "targetIndex" => (⟨p, e p O⟩ : Theta)

private theorem componentPacket_compare (orbit : orbitComparison)
    (p : SemistandardSpectralIndex i) (hp : p.IsProper) (O : Orb(p))
    (f f' : C) (x y : rationalPoints G) (L : ℂ →L[ℝ] ℂ)
    (hMul : ∀ (omega : GlobalForm.OrbitPoint a ha muM ⟨p, O⟩) (z : ℂ),
      L (density ⟨p, O⟩ omega * z) = density ⟨p, O⟩ omega * L z)
    (hChar : ∀ (A B : Rep(p)) (hA : SquareInt(p,A)) (hB : SquareInt(p,B)),
      rel p A B → L (character p A hA (leftTranslate x (checkC f))) =
        character p B hB (leftTranslate y (checkC f'))) :
    L (packet ⟨p, O⟩ (sectionAt ⟨p, O⟩ (properLift f)) x) =
      packet ⟨p, e p O⟩ (sectionAt ⟨p, e p O⟩ (properLift f')) y := by
  have hpoint (A : ComponentOrbitRepresentative a ha muM sourceIndex) :
      L (liftedIntegrand(sourceIndex,f,x) (pointAt sourceIndex A)) =
        liftedIntegrand(targetIndex,f',y) (orbit.pointEquiv p hp O (pointAt sourceIndex A)) := by
    obtain ⟨B, hB, hR, hD⟩ := orbit.representative p hp O A
    have hc := properFourierCoefficient_trace hG hi hnu hKc hPK rho a ha muM d rs hsw hdelta hT
      hsm hfs sourceIndex hp A f x
    have hc' := properFourierCoefficient_trace hG hi hnu hKc hPK rho a ha muM d rs hsw hdelta hT
      hsm hfs targetIndex hp B f' y
    have htransport := congrArg liftedCoefficient(targetIndex,f',y) hB
    have hm := hMul (pointAt sourceIndex A) (liftedCoefficient(sourceIndex,f,x) (pointAt sourceIndex A))
    have hw := orbit.density_eq p hp O (pointAt sourceIndex A)
    have hz := hChar A.val B.val (sqAt(sourceIndex,A)) (sqAt(targetIndex,B)) hR
    have h := map_orbit_integrand L hm hw hc (htransport.trans hc') hD hz
    exact h
  have hsource := componentPacket_eq_orbitIntegral hG a ha muM d rs hindex Q
    sourceIndex (liftedComponent(sourceIndex,f)) x
  have htarget := componentPacket_eq_orbitIntegral hG a ha muM d rs hindex Q
    targetIndex (liftedComponent(targetIndex,f')) y
  have hint := componentOrbitIntegrable hG a ha muM d rs hindex Q
    sourceIndex (liftedComponent(sourceIndex,f)) x
  have h := map_integral_transport (orbit.pointEquiv p hp O) L
    liftedIntegrand(sourceIndex,f,x) liftedIntegrand(targetIndex,f',y)
    hsource htarget hint (orbit.measurePreserving p hp O)
    (orbit.pointEquiv p hp O).measurableEmbedding (pointAt sourceIndex)
    (componentOrbitPoint_surjective a ha muM sourceIndex) hpoint
  exact h

set_option hygiene false in
local notation "summand(" v "," g ")" => fun t : Theta =>
  (weight t.1 : ℂ) * packet t (sectionAt t (v)) (g)

omit [∀ t, (muM t).IsInvInvariant] in
private theorem weightedPacket_support_subset (v : SmoothSections) (g : rationalPoints G) :
    Function.support summand(v,g) ⊆ FiniteSupportSections.support v.val := by
  intro t ht
  change v.val t ≠ 0
  intro hz
  have hzero : sectionAt t v = 0 := Subtype.ext hz
  exact ht (by change (weight t.1 : ℂ) * packet t (sectionAt t v) g = 0; simp [hzero])

private theorem properSynthesis_apply_finsum (f : C) (g : rationalPoints G) :
    properSynthesis f g = ∑ᶠ t, (weight t.1 : ℂ) * packet t (sectionAt t (properLift f)) g := by
  change weightedSynthesis hG a ha muM d rs hindex Q K0 hK0 (properLift f) g = _
  rw [weightedSynthesis_apply]
  symm
  apply finsum_eq_sum_of_support_subset
  intro t ht
  exact (properLift f).property.2.mem_toFinset.mpr
    (weightedPacket_support_subset hG a ha muM d rs hindex Q K0 hK0 (properLift f) g ht)

private theorem map_sigma_weighted_finsum {P : Type*} {O : P → Type*}
    (L : ℂ →L[ℝ] ℂ) (e : ∀ p, O p ≃ O p) (w : P → ℝ) (u v : (Σ p, O p) → ℂ)
    {a b : ℂ} (ha : a = ∑ᶠ t, (w t.1 : ℂ) * u t) (hb : b = ∑ᶠ t, (w t.1 : ℂ) * v t)
    (hfin : (Function.support (fun t => (w t.1 : ℂ) * u t)).Finite)
    (heq : ∀ p (o : O p), L (u ⟨p, o⟩) = v ⟨p, e p o⟩) :
    L a = b := by
  refine (congrArg L ha).trans <| (L.toLinearMap.toAddMonoidHom.map_finsum hfin).trans <|
    Eq.trans ?_ hb.symm
  apply finsum_eq_of_bijective (Equiv.sigmaCongrRight e) (Equiv.sigmaCongrRight e).bijective
  rintro ⟨p, o⟩
  change L ((w p : ℂ) * u ⟨p, o⟩) = (w p : ℂ) * v ⟨p, e p o⟩
  rw [map_real_mul, heq]

private theorem liftedPacket_eq_zero (t : Theta) (ht : ¬ t.1.IsProper) (f : C)
    (g : rationalPoints G) : liftedPacket(t,f,g) = 0 := by
  have hz := properFourierComponent_zero hG hi hnu hKc hPK rho a ha muM d hsw hdelta hT hsm hfs
    t ht f
  exact (congrArg (fun v => packet t v g) hz).trans (congrFun (map_zero (packet t)) g)

private theorem properSynthesis_compare (orbit : orbitComparison)
    (f f' : C) (x y : rationalPoints G) (L : ℂ →L[ℝ] ℂ)
    (hMul : ∀ (t : Theta), t.1.IsProper →
      ∀ (omega : GlobalForm.OrbitPoint a ha muM t) (z : ℂ),
        L (density t omega * z) = density t omega * L z)
    (hChar : ∀ (p : SemistandardSpectralIndex i) (A B : Rep(p))
      (hA : SquareInt(p,A)) (hB : SquareInt(p,B)),
      rel p A B → L (character p A hA (leftTranslate x (checkC f))) =
        character p B hB (leftTranslate y (checkC f'))) :
    L (properSynthesis f x) = properSynthesis f' y := by
  let w : SemistandardSpectralIndex i → ℝ := weight
  let u : Theta → ℂ := fun t => liftedPacket(t,f,x)
  let v : Theta → ℂ := fun t => liftedPacket(t,f',y)
  have hcomponent (p : SemistandardSpectralIndex i) (O : Orb(p)) :
      L (u sourceIndex) = v targetIndex := by
    by_cases hp : p.IsProper
    · have h := componentPacket_compare hG hi hnu hKc hPK rho a ha muM d rs hindex Q hsw hdelta hT
        hsm hfs orbit p hp O f f' x y L (hMul sourceIndex hp) (hChar p)
      exact h
    · have hz := liftedPacket_eq_zero hG hi hnu hKc hPK rho a ha muM d rs hindex Q hsw hdelta hT
        hsm hfs sourceIndex hp f x
      have hz' := liftedPacket_eq_zero hG hi hnu hKc hPK rho a ha muM d rs hindex Q hsw hdelta hT
        hsm hfs targetIndex hp f' y
      exact (congrArg L hz).trans ((map_zero L).trans hz'.symm)
  have hsource : properSynthesis f x = ∑ᶠ t, (w t.1 : ℂ) * u t :=
    properSynthesis_apply_finsum hG hi hnu hKc hPK rho a ha muM d rs hindex Q
      K0 hK0 hsw hdelta hT hsm hfs f x
  have htarget : properSynthesis f' y = ∑ᶠ t, (w t.1 : ℂ) * v t :=
    properSynthesis_apply_finsum hG hi hnu hKc hPK rho a ha muM d rs hindex Q
      K0 hK0 hsw hdelta hT hsm hfs f' y
  have hsupport : (Function.support (fun t => (w t.1 : ℂ) * u t)).Finite :=
    (properLift f).property.2.subset
      (weightedPacket_support_subset hG a ha muM d rs hindex Q K0 hK0 (properLift f) x)
  with_reducible
    have hsum := @map_sigma_weighted_finsum (SemistandardSpectralIndex i) (fun p => Orb(p))
      L e w u v (properSynthesis f x) (properSynthesis f' y)
    refine hsum hsource htarget hsupport ?_
    intro p o
    exact hcomponent p o

/-- The three VIII.2.2 comparisons on the actual subtracted synthesis term. -/
def ProperFourierSynthesisSymmetryStatement : Prop :=
  SemistandardInducedCharacterSymmetryStatement hG hi hnu hKc hPK rho a ha muM d hsw hT →
    ProperOrbitSymmetryStatement a ha muM d hindex hG rs Q →
      ∀ (f : C) (g : rationalPoints G),
        properSynthesis f g⁻¹ = properSynthesis (checkC f) g ∧
        conj (properSynthesis f g) = properSynthesis (Space.complexConj f) g ∧
        ∀ χ : rationalUnitaryUnramifiedCharacters G,
          properSynthesis f g * (χ.val g : ℂ) =
            properSynthesis (rationalSchwartzUnitaryTwist hG hKc hPK rho χ f) g

/-- VII.1.1(iii), measure transport, and sum reindexing give all three
proper-synthesis comparisons. -/
theorem properFourierSynthesis_symmetry :
    ProperFourierSynthesisSymmetryStatement hG hi hnu hKc hPK rho a ha muM d rs hindex Q K0 hK0
      hsw hdelta hT hsm hfs := by
  intro hchar horbit f g
  rcases horbit with ⟨⟨eCheck, ⟨hCheck⟩⟩, ⟨eConj, ⟨hConj⟩⟩, hTwist, hReal⟩
  refine ⟨?_, ?_, ?_⟩
  · exact properSynthesis_compare hG hi hnu hKc hPK rho a ha muM d rs hindex Q K0 hK0
      hsw hdelta hT hsm hfs hCheck f (checkC f) g⁻¹ g (ContinuousLinearMap.id ℝ ℂ)
      (fun _ _ _ _ => rfl) (fun p A B hA hB h => by
        simpa only [ContinuousLinearMap.id_apply, Space.check_check] using hchar.1 p A B hA hB h f g)
  · exact properSynthesis_compare hG hi hnu hKc hPK rho a ha muM d rs hindex Q K0 hK0
      hsw hdelta hT hsm hfs hConj f (Space.complexConj f) g g Complex.conjCLE.toContinuousLinearMap
      (fun t ht omega z => by
        change conj (density t omega * z) = density t omega * conj z
        rw [map_mul, hReal t ht omega])
      (fun p A B hA hB h => hchar.2.1 p A B hA hB h f g)
  · intro χ
    obtain ⟨hχ⟩ := hTwist χ
    let mulChar : ℂ →L[ℝ] ℂ := (χ.val g : ℂ) • ContinuousLinearMap.id ℝ ℂ
    have hmul (t : Theta) (_ : t.1.IsProper) (omega : GlobalForm.OrbitPoint a ha muM t) (z : ℂ) :
        mulChar (density t omega * z) = density t omega * mulChar z :=
      mul_left_comm (χ.val g : ℂ) (density t omega) z
    simpa only [mulChar, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      mul_comm (χ.val g : ℂ)] using
      properSynthesis_compare hG hi hnu hKc hPK rho a ha muM d rs hindex Q K0 hK0
        hsw hdelta hT hsm hfs hχ f (rationalSchwartzUnitaryTwist hG hKc hPK rho χ f) g g mulChar
        hmul (fun p A B hA hB h => hchar.2.2 χ p A B hA hB h f g)

end Langlands.HarishChandraSchwartz.RationalSemistandard.GlobalSynthesis

import Langlands.Covering.KazhdanPatterson.KPRankTwoTwistedInducingForms
import Langlands.Global.AdelicIntertwiningRepresentativeProof
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped _root_.Topology
open scoped Real
open Langlands.Global.InducedInnerProductIntegrable
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  (J : ArthurTruncation.StandardIndex hG hi ν)
variable {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
  (proj : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots)

local notation "H" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)
local notation "AI" => ArthurTruncation.StandardIndex hG hi ν
local notation "P[" S "]" => Standard.parabolicScheme i ν (ArthurTruncation.StandardIndex.roots S)
local notation "M[" S "]" => Standard.leviScheme i ν (ArthurTruncation.StandardIndex.roots S)
local notation "p[" S "]" => Standard.parabolicHom i ν (ArthurTruncation.StandardIndex.roots S)
local notation "l[" S "]" => Standard.leviToParabolic i ν (ArthurTruncation.StandardIndex.roots S)
local notation "u[" S "]" => Standard.unipotentToParabolic i ν (ArthurTruncation.StandardIndex.roots S)
open scoped Classical TensorProduct
attribute [local irreducible] inducedHilbertSpace relativeSymmetricFamilySpace
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
private local instance (fam : StandardParabolicFamily F G) (S : Langlands.Global.StandardIndex F G fam.i fam.ν) :
    Mono (CommGroupScheme.groupHom (fam.f S)).hom.hom.left := (fam.standardPresentation S).mono_groupHom_f
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU
local notation "S₀" => familyIndex (Fam) J

set_option quotPrecheck false
local notation "Sq" => IsSquareIntegrableInducedForm K (hK J).isCompact rho hs hc p[J] u[J] l[J]
local notation "Reg" => IsStandardRegularParameter (ν := ν) D J.roots
local notation "W" => (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
local notation "jU" => (u[J] ≫ p[J])
local notation "dm" w => intertwiningMeasure F p[J] u[J] (u[J] ≫ p[J]) (innerAdelicPoint F G w)
local notation "Tw" => TwistedInducedForm hG hi J hK rho hs hc
local notation "Sec" => weylSection hG hi D J hK rho hs hc proj

/-- Scattering data for a fixed finite family of inputs and one choice of
Weyl representative. Both the convergence threshold and the output forms
are independent of the eventual linear combination of these inputs. -/
structure SharedScattering (w : W) (c : M[J] ⟶ M[J]) {m : ℕ} (v : Fin m → H → ℂ) where
  k : Fin m → ℕ
  ψ : ∀ r, Fin (k r) → H → ℂ
  a : ∀ r, Fin (k r) → Λ → ℂ
  U : Fin m → Set Λ
  hψ : ∀ r j, Tw (ψ r j)
  him : ∀ r, range (imaginaryParameter F P[J]) ⊆ U r
  ha : ∀ r j, IsMeromorphicInCoordinatesOn (a r j) (U r)
  chamber : ∃ R : ℝ, ∀ lam, Reg R lam → ∀ r g,
    Integrable ((hK J).intertwiningIntegrand u[J] (jU) w (v r) lam g) (dm w) ∧
    (hK J).intertwiningOperator (hK J) u[J] l[J] u[J] c (proj J) w (v r) lam g =
      ∑ j, a r j lam * ψ r j g

local notation "Shared" => SharedScattering hG hi D J hK rho hs hc proj
set_option maxHeartbeats 4800000

include hν in
theorem exists_sharedScattering (hk : IsMaximalCompactSubgroup F G K)
    (hr : IsClosedSubgroup rho) (hp : l[J] ≫ proj J = 𝟙 _)
    {w : W} {c : M[J] ⟶ M[J]} (hw : IsWeylConjugation p[J] l[J] p[J] l[J] w c)
    {m : ℕ} {v : Fin m → H → ℂ} (hv : ∀ r, Tw (v r)) :
    Nonempty (Shared w c v) := by
  choose k ψ a U hψ him ha R hR using fun r => TwistedInducedForm.scattering hG hi hν D J
    hK rho hs hc proj hk hr hp hw (hv r)
  obtain ⟨T,hT⟩ := (finite_range R).bddAbove
  exact ⟨⟨k,ψ,a,U,hψ,him,ha,T,fun lam h r => hR r lam fun b hb hn =>
    (hT (mem_range_self r)).trans_lt (h b hb hn)⟩⟩

variable {m : ℕ} {v : Fin m → AdelicGroupPoints F G → ℂ}
  {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X}
  {c : Standard.leviScheme i ν J.roots ⟶ Standard.leviScheme i ν J.roots}
  (S : SharedScattering hG hi D J hK rho hs hc proj w c v)

/-- Linear combination of the continued expansions at fixed input coordinates. -/
def SharedScattering.value (b : Fin m → Λ → ℂ) (lam : Λ) (g : H) : ℂ :=
  ∑ r, b r lam * ∑ j, S.a r j lam * S.ψ r j g

local notation "Val" => SharedScattering.value hG hi D J hK rho hs hc proj S

theorem SharedScattering.meromorphic (hfin : FiniteDimensional ℂ Λ)
    {b : Fin m → Λ → ℂ} (hb : ∀ r, IsMeromorphicInCoordinatesOn (b r) univ)
    (g : H) : IsMeromorphicInCoordinatesOn (fun lam => Val b lam g)
      (⋂ r, ⋂ _ : Fin (S.k r), S.U r) := by
  letI := hfin
  have hd : IsOpenDenseInCoordinates (⋂ r, ⋂ _ : Fin (S.k r), S.U r) :=
    isOpenDenseInCoordinates_iInter fun r => isOpenDenseInCoordinates_iInter fun j =>
      (S.ha r j).isOpenDenseInCoordinates
  unfold SharedScattering.value
  apply isMeromorphicInCoordinatesOn_sum' Finset.univ hd
  intro r _
  have ha : IsMeromorphicInCoordinatesOn (fun lam => ∑ j, S.a r j lam * S.ψ r j g)
      (⋂ r, ⋂ _ : Fin (S.k r), S.U r) := by
    apply isMeromorphicInCoordinatesOn_sum' Finset.univ hd
    intro j _
    exact ((S.ha r j).mono' hd (fun _ hx => mem_iInter.mp (mem_iInter.mp hx r) j)).mul_const' hd _
  exact ((hb r).mul ha).mono' hd (fun x hx => ⟨mem_univ x,hx⟩)

theorem SharedScattering.regular (b : Fin m → Λ → ℂ) :
    ∃ R : ℝ, ∀ lam, Reg R lam → ∀ g,
      (hK J).intertwiningOperator (hK J) u[J] l[J] u[J] c (proj J) w
        (fun x => ∑ r, b r lam * v r x) lam g = Val b lam g := by
  obtain ⟨R,hR⟩ := S.chamber
  refine ⟨R, fun lam hl g => ?_⟩
  rw [(hK J).intertwiningOperator_sum_mul (hK J) u[J] l[J] u[J] c (proj J) w v
    (fun r => b r lam) lam g (fun r => (hR lam hl r g).1)]
  exact Finset.sum_congr rfl fun r _ => congrArg (b r lam * ·) (hR lam hl r g).2

variable {φ : AdelicGroupPoints F G → ℂ} {f : C_c(AdelicGroupPoints F G, ℂ)}
  {B : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → AdelicGroupPoints F G → ℂ}
  (A : StandardExpansion hG hi D J hK rho hs hc proj φ f B)

include hν in
theorem weylSection_representative (hk : IsMaximalCompactSubgroup F G K)
    (hr : IsClosedSubgroup rho) (hp : l[J] ≫ proj J = 𝟙 _)
    (hw : IsWeylConjugation p[J] l[J] p[J] l[J] w c) (t : Fin (A.size J))
    (he : weylParameter l[J] (A.cw J t) (proj J) = weylParameter l[J] c (proj J)) :
    ∃ R : ℝ, ∀ lam, Reg R lam → ∀ g,
      Sec A t lam g = (hK J).intertwiningOperator (hK J) u[J] l[J] u[J] c (proj J) w
        ((hK J).inducedConvolution lam f φ) lam g := by
  obtain ⟨R,hR⟩ := weylSection_regular hG hi hν D J hK rho hs hc proj A hk hr t
  refine ⟨R, fun lam hl g => (hR lam hl g).trans ?_⟩
  let fam := Fam
  let I := S₀
  have hP := (fam.isCompatible I).parabolic
  have hU := fam.isUnipotentRadical I
  have hl' := (fam.isCompatible I).levi
  have hmul := fam.isIso_subgroupMultiplication_levi_radical I
  exact intertwiningRepresentativeIndependence F G _ _ _ _ _ _ (fam.p I) (fam.iU I)
    (fam.l I) (fam.p I) (fam.iU I) (fam.l I) (proj J) (A.w J t) w (A.cw J t) c hG
    hP hU hl' hmul hP hU hl' hmul hp (A.hw J t) hw he K (hK J) (hK J) rho hs hc _ hk hr
    (StandardExpansion.convolution_sq hG hi D J hK rho hs hc proj A lam).1 lam g

include hν in
/-- On the imaginary axis the continued Weyl section is given by the same
scattering data for every character twist having the indicated coordinates. -/
theorem SharedScattering.on_imaginary (hk : IsMaximalCompactSubgroup F G K)
    (hr : IsClosedSubgroup rho) (hp : l[J] ≫ proj J = 𝟙 _)
    (hw : IsWeylConjugation p[J] l[J] p[J] l[J] w c) (t : Fin (A.size J))
    (he : weylParameter l[J] (A.cw J t) (proj J) = weylParameter l[J] c (proj J))
    {ω : H →* ℂˣ} (hω : IsAutomorphicTwist ω) {b : Fin m → Λ → ℂ}
    (hb : ∀ r, IsMeromorphicInCoordinatesOn (b r) univ)
    (hv : ∀ lam, (hK J).inducedConvolution lam f φ =
      characterMultiple ω (fun g => ∑ r, b r lam * v r g))
    (x : RealCharacterParameter F P[J]) (g : H) :
    Sec A t (imaginaryParameter F P[J] x) g = Val b (imaginaryParameter F P[J] x) g * (ω g : ℂ) := by
  obtain ⟨R,hR⟩ := weylSection_representative hG hi hν D J hK rho hs hc proj A hk hr hp hw t he
  obtain ⟨T,hT⟩ := SharedScattering.regular hG hi D J hK rho hs hc proj S b
  have hfin : FiniteDimensional ℂ Λ := (A.hE g).1
  let e := (Module.finBasis ℂ Λ).equivFun.symm
  obtain ⟨lam,hl⟩ := exists_isStandardRegularParameter hG hi hν D (S₀).property (max R T)
  have ho : {s | Reg (max R T) (e s)}.Nonempty := ⟨e.symm lam, by simpa only [mem_ofPred_eq,
    LinearEquiv.apply_symm_apply] using hl⟩
  have hm := SharedScattering.meromorphic hG hi D J hK rho hs hc proj S hfin hb g
  refine (weylSection_meromorphic hG hi D J hK rho hs hc proj A t g).eqOn_of_eqOn_open
    (hm.mul_const' hm.isOpenDenseInCoordinates (ω g : ℂ)) e
    (isOpen_setOf_isStandardRegularParameter hi D (max R T) e) ho ?_
    ⟨mem_iInter.mpr fun _ => A.him' ⟨_,rfl⟩,
      mem_iInter.mpr fun r => mem_iInter.mpr fun _ => S.him r ⟨_,rfl⟩⟩
  intro s hs'
  change Sec A t (e s) g = Val b (e s) g * (ω g : ℂ)
  have hu : IsUnipotent (Standard.unipotentScheme i ν J.roots) :=
    ((Fam).isUnipotentRadical (S₀)).1.isUnipotent
  rw [hR _ (fun α ha hn => (le_max_left _ _).trans_lt (hs'.1 α ha hn)) g, hv,
    hω.intertwining (hK J) u[J] hu, characterMultiple,
    hT _ (fun α ha hn => (le_max_right _ _).trans_lt (hs'.1 α ha hn)) g, mul_comm]

end Langlands.KazhdanPatterson.RankTwoMoments

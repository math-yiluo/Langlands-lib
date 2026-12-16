import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylCharacter
import Langlands.Covering.KazhdanPatterson.KPRankTwoLeviCharacter
import Langlands.Global.AdelicIntertwiningLeviRestriction
import Langlands.Global.AdelicIntertwiningStabilizerModulusProof
import Langlands.Global.AdelicIntertwiningConvolution
import Langlands.Analysis.Meromorphic.RootFactorizedExpansion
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
section Character
variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {l : M ⟶ P}
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
local notation "H" => AdelicGroupPoints F G
local notation "D" => AdelicGroupPoints F M
local notation "δ" => parameterPower F P (halfModulusParameter F P)
variable {v : AdelicGroupPoints F G → ℂ} {χ : AdelicGroupPoints F M →* ℂˣ}

/-- The untwisted induced convolution preserves the normalized character law. -/
theorem IsInducingCharacter.convolution (h : IsInducingCharacter p l v χ)
    (lam : ComplexCharacterParameter F P) (f : H → ℂ) :
    IsInducingCharacter p l (hK.inducedConvolution lam f v) χ := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun m g => ?_⟩
  unfold IsIwasawaCompact.inducedConvolution
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [IsIwasawaCompact.inducedRightTranslate, mul_assoc (map F P G p _),
    hK.heightPower_map_mul, h.twist hK lam m (g * y), parameterPower_neg]
  have hn := parameterPower_ne_zero lam (map F M P l m)
  field_simp

/-- The character transported along a Weyl conjugation of the Levi. -/
def weylCharacter (c : M ⟶ M) (χ : D →* ℂˣ) : D →* ℂˣ :=
  χ.comp (map F M M c).toMonoidHom

variable [IsAffine U.X.left] [IsAffineHom U.X.hom] [LocallyOfFiniteType U.X.hom]
  {iU : U ⟶ P} [IsClosedImmersion (iU ≫ p).hom.hom.left]

/-- The normalized intertwining operator transports the inducing character.
This formula concerns the integral itself, before continuation. -/
theorem IsInducingCharacter.intertwining (h : IsInducingCharacter p l v χ)
    (hG : IsConnectedReductive G) (hp : IsParabolicSubgroup p)
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (hl : IsRationalLeviSubgroup l)
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M ⟶ M}
    (hw : IsWeylConjugation p l p l w c) {πM : P ⟶ M} (hπ : l ≫ πM = 𝟙 M)
    (hv : Continuous v) (hu : IsLeftInvariantUnder F G (parabolicUnipotentImage F p iU) v)
    (lam : ComplexCharacterParameter F P) (m : D) (g : H) :
    hK.intertwiningOperator hK iU l iU c πM w v lam (map F P G p (map F M P l m) * g) =
      δ (map F M P l m) * (weylCharacter c χ m : ℂ) *
        hK.intertwiningOperator hK iU l iU c πM w v lam g := by
  have he := hK.intertwiningOperator_levi_mul hK intertwiningStabilizerModulus hG hp hU hl
    hp hU hl hw hπ hv hu lam m g
  simp only [map_comp_eq_map_map c l, h.2.2.2.2, mul_assoc, integral_const_mul, parameterPower_neg] at he
  apply mul_left_cancel₀ (inv_ne_zero (parameterPower_ne_zero (halfModulusParameter F P) (map F M P l m)))
  rw [he]
  unfold IsIwasawaCompact.intertwiningOperator IsIwasawaCompact.intertwiningIntegral
    IsIwasawaCompact.intertwiningIntegrand IsIwasawaCompact.parameterTwist
  change _ = (δ (map F M P l m))⁻¹ * (δ (map F M P l m) * (χ (map F M M c m) : ℂ) * _)
  simp only [mul_assoc, inv_mul_cancel_left₀ (parameterPower_ne_zero (halfModulusParameter F P) (map F M P l m))]
  have hn := parameterPower_ne_zero (halfModulusParameter F P) (map F M P l (map F M M c m))
  field_simp

end Character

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

variable {v : AdelicGroupPoints F G → ℂ} {f : C_c(AdelicGroupPoints F G, ℂ)}
  {B : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → AdelicGroupPoints F G → ℂ}
  (A : StandardExpansion hG hi D J hK rho hs hc proj v f B)
local notation "Sec" => weylSection hG hi D J hK rho hs hc proj
local notation "Reg" => IsStandardRegularParameter (ν := ν) D J.roots

include hν in
/-- The continued sum agrees in a sufficiently positive chamber with the
intertwining integral of the convolved vector. -/
theorem weylSection_regular (hk : IsMaximalCompactSubgroup F G K) (hr : IsClosedSubgroup rho)
    (t : Fin (A.size J)) : ∃ R : ℝ, ∀ lam, Reg R lam → ∀ g,
      Sec A t lam g = (hK J).intertwiningOperator (hK J) u[J] l[J] u[J] (A.cw J t)
        (proj J) (A.w J t) ((hK J).inducedConvolution lam f v) lam g := by
  let fam := Fam
  let I := S₀
  let : Fintype (relativeWeylGroup fam.i) := @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
  have hU := fam.isUnipotentRadical I
  obtain ⟨R,hR⟩ := A.hsum J t
  choose R' hR' using fun j => intertwiningIntegrability F G _ _ _ _ _ _ _ (fam.p I) (fam.iU I)
    (fam.l I) (fam.a I) (fam.standardPresentation I) (fam.isSplitTorus_splitComponent I)
    fam.isSplitTorus_torus (fam.p I) (fam.iU I) (fam.l I) (A.w J t) (A.cw J t) hG hU
    (fam.isCompatible I).parabolic hU (fam.isCompatible I).levi
    (fam.isIso_subgroupMultiplication_levi_radical I) (A.hw J t) K (hK J) rho hs hc (A.vec j) hk hr
    (A.hvec j).1
  obtain ⟨R₁,hR₁⟩ := (finite_range R').bddAbove
  obtain ⟨R₂,hR₂⟩ := standardThreshold hG hi hν D J R₁
  refine ⟨max R R₂, fun lam h g => ?_⟩
  have h₂ := hR₂ lam (fun a ha hn => (le_max_right _ _).trans_lt (h a ha hn))
  rw [A.hconv, (hK J).intertwiningOperator_sum_mul (hK J) u[J] l[J] u[J] (A.cw J t) (proj J)
    (A.w J t) A.vec (fun j => A.b j lam) lam g (fun j => hR' j lam
      (fun a ha => (hR₁ (mem_range_self j)).trans_lt (h₂ a ha)) g)]
  exact (hR lam (fun a ha hn => (le_max_left _ _).trans_lt (h a ha hn)) g).symm

/-- The pointwise sum has a common meromorphic domain containing the imaginary axis,
including when the expansion has no summands. -/
theorem weylSection_meromorphic (t : Fin (A.size J)) (g : H) :
    IsMeromorphicInCoordinatesOn (fun lam => Sec A t lam g) (⋂ _j : Fin A.k, A.DM) := by
  have hfin : FiniteDimensional ℂ Λ := (A.hE g).1
  have hd : IsOpenDenseInCoordinates (⋂ _j : Fin A.k, A.DM) :=
    isOpenDenseInCoordinates_iInter fun j => (A.ha J t j).isOpenDenseInCoordinates
  unfold weylSection
  apply isMeromorphicInCoordinatesOn_sum' (X := Λ) Finset.univ hd
  intro j _
  exact ((A.ha J t j).mono' hd (fun _ hx => mem_iInter.mp hx j)).mul_const' hd _

include hν in
/-- The continued section transforms by the Weyl conjugate of the inducing
character at every imaginary parameter. -/
theorem weylSection_eigen (hk : IsMaximalCompactSubgroup F G K) (hr : IsClosedSubgroup rho)
    (hp : l[J] ≫ proj J = 𝟙 _) {χ : AdelicGroupPoints F M[J] →* ℂˣ}
    (hχ : IsInducingCharacter p[J] l[J] v χ) (t : Fin (A.size J)) (x : RealCharacterParameter F P[J])
    (m : normOneSubgroup F M[J]) :
    leviShift p[J] l[J] m (Sec A t (imaginaryParameter F P[J] x)) =
      (weylCharacter (A.cw J t) χ m : ℂ) • Sec A t (imaginaryParameter F P[J] x) := by
  funext g
  let fam := Fam
  let I := S₀
  let mg := map F P[J] G p[J] (map F M[J] P[J] l[J] m) * g
  let z := (weylCharacter (A.cw J t) χ m : ℂ)
  change Sec A t (imaginaryParameter F P[J] x) mg = z * Sec A t (imaginaryParameter F P[J] x) g
  rw [mul_comm]
  obtain ⟨R,hR⟩ := weylSection_regular hG hi hν D J hK rho hs hc proj A hk hr t
  have hfin : FiniteDimensional ℂ Λ := (A.hE g).1
  let e := (Module.finBasis ℂ Λ).equivFun.symm
  obtain ⟨lam,hl⟩ := exists_isStandardRegularParameter hG hi hν D I.property R
  have ho : {s | Reg R (e s)}.Nonempty := ⟨e.symm lam, by simpa only [mem_ofPred_eq,
    LinearEquiv.apply_symm_apply] using hl⟩
  have hmer := weylSection_meromorphic hG hi D J hK rho hs hc proj A t
  have hx : imaginaryParameter F P[J] x ∈ ⋂ _j : Fin A.k, A.DM :=
    mem_iInter.mpr fun _ => A.him' ⟨_,rfl⟩
  refine (hmer mg).eqOn_of_eqOn_open ((hmer g).mul_const' (hmer g).isOpenDenseInCoordinates z) e
    (isOpen_setOf_isStandardRegularParameter hi D R e) ho ?_ ⟨hx,hx⟩
  intro s hs'
  change Sec A t (e s) mg = Sec A t (e s) g * z
  rw [hR _ hs'.1 mg, hR _ hs'.1 g, mul_comm _ z]
  have hv : Continuous ((hK J).inducedConvolution (e s) f v) := by
    rw [A.hconv]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (A.hvec j).1.2.1.1
  have hu : IsLeftInvariantUnder F G (parabolicUnipotentImage F p[J] u[J])
      ((hK J).inducedConvolution (e s) f v) := by
    rw [A.hconv]
    intro y hy a
    exact Finset.sum_congr rfl fun j _ => congrArg (A.b j (e s) * ·)
      ((A.hvec j).1.1 y (Subgroup.mem_sup_left hy) a)
  have : Smooth (fam.U I).X.hom := (fam.isUnipotentRadical I).1.smooth
  have : IsClosedImmersion (fam.iU I ≫ p[J]).hom.hom.left := fam.closedU I
  have hc' := (hχ.convolution (hK J) (e s) f).intertwining (hK J) hG
    (fam.isCompatible I).parabolic (fam.isUnipotentRadical I) (fam.isCompatible I).levi
    (A.hw J t) hp hv hu (e s) m g
  rw [parameterPower_map_of_mem_normOne _ l[J] m.property, one_mul] at hc'
  exact hc'

variable (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (Standard.parabolicHom i ν J.roots))

variable (L : ∀ S : ArthurTruncation.StandardIndex hG hi ν, LeviChart hG hi S hK)
  (Z : CentreChart (F := F) (i := i))
  (hL : ChartL2 hG hi J hK rho hs hc (L J))
variable (hcomm : ∀ x y : AdelicGroupPoints F (Standard.leviScheme i ν J.roots), x * y = y * x)
variable {v' : AdelicGroupPoints F G → ℂ} {f' : C_c(AdelicGroupPoints F G, ℂ)}
  {B' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → AdelicGroupPoints F G → ℂ}
  (A' : StandardExpansion hG hi D J hK rho hs hc proj v' f' B')
set_option quotPrecheck false
local notation "Gram" => weylGram hG hi D J hK rho hs hc proj (fun S => (L S).measure) (fun S => (L S).n)
  (fun S => (L S).e) (fun S => (L S).β) Z.c

include hν hL hcomm in
/-- Mixed coefficients vanish if the transported characters differ on the norm-one Levi. -/
theorem weylGram_eq_zero_of_character (hk : IsMaximalCompactSubgroup F G K) (hr : IsClosedSubgroup rho)
    (hp : l[J] ≫ proj J = 𝟙 _) {χ χ' : AdelicGroupPoints F M[J] →* ℂˣ}
    (hχ : IsInducingCharacter p[J] l[J] v χ) (hχ' : IsInducingCharacter p[J] l[J] v' χ')
    (t : Fin (A.size J)) (t' : Fin (A'.size J)) (a b : ℝ)
    (m : normOneSubgroup F M[J])
    (hne : weylCharacter (A.cw J t) χ m ≠ weylCharacter (A'.cw J t') χ' m) :
    Gram A A' (corootPath (L J).e er) t t' a b = 0 := by
  let z := weylCharacter (A.cw J t) χ m
  let z' := weylCharacter (A'.cw J t') χ' m
  refine weylGram_eq_zero_of_distinct hG hi D J hK rho hs hc proj er L Z hL A A' hcomm t t' a b m z z'
    (weylSection_eigen hG hi hν D J hK rho hs hc proj A hk hr hp hχ t (er (fun _ => a)).val m)
    (weylSection_eigen hG hi hν D J hK rho hs hc proj A' hk hr hp hχ' t' (er (fun _ => b)).val m) ?_
  have hz : ‖(z' : ℂ)‖ = 1 := hχ'.2.1 (map F M[J] M[J] (A'.cw J t') m)
  intro he
  apply hne
  apply Units.ext
  apply mul_left_cancel₀ (show conj (z' : ℂ) ≠ 0 by simp)
  change conj (z' : ℂ) * (z : ℂ) = conj (z' : ℂ) * (z' : ℂ)
  rw [he, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

end Langlands.KazhdanPatterson.RankTwoMoments

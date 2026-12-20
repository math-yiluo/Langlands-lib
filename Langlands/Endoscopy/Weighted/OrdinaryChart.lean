import Langlands.Endoscopy.Weighted.LocalLieFamily
import Langlands.Endoscopy.Weighted.OrdinaryMatching
import Langlands.Endoscopy.Weighted.ConjugateToralChart
import Langlands.Endoscopy.Weighted.ToralConjugationProof
import Langlands.Endoscopy.Weighted.WeylUnitCentralizer
import Langlands.Endoscopy.LocalDuality.TorusDualityProof
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Centralizer charts for an ordinary local family -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLieFamily

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open GeometricLie LocalDuality Representation
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}

local notation "K" => SeparableClosure F
local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "BG" => GroupScheme.baseChange (algebraBaseMap F K)

local instance affineExtension {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] : IsAffineHom ((BG).obj M).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K)))

/-- The rational centralizer of the base point, with the conjugation taking
it to the pinned torus and the class map for the evaluation cup. -/
structure OrdinaryChart (U : LocalLieFamily C e) (b : RegularParameter π ρ S)
    (X : ToralPoint D K) where
  hx : toralOrbit S X = b.val
  T : CommGroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffine T.X.left]
  j : T.toGrp ⟶ C.M
  hj : (Lie.elementCentralizer C.M (U.y b).toMul).IsRepresentedBy j
  hm : IsMaximalTorus j
  g : Points K C.M
  z : RegularCartan C.P.toSplitPinning
  hz : z.x = C.L.coordinates X
  hg : adjoint C.M K g (extend K C.M (U.y b)).val = Lie.targetMapLinear C.P.inclusion K
    (Lie.kernelBaseChangeLinearEquiv F K C.P.torus.toGrp K (Additive.ofMul z.ξ))
  c : (BC).obj T ≅ (BC).obj C.P.torus
  conj : ConjugatesTori K j C.P.inclusion g c
  d : TorusH1 F K T ≃* TorusClasses F K T
  hd : IsTorusClassMap F K T d

attribute [instance] OrdinaryChart.affine

namespace OrdinaryChart

variable {U : LocalLieFamily C e} {b : RegularParameter π ρ S}
  {X : ToralPoint D (SeparableClosure F)}

theorem nonempty (U : LocalLieFamily C e)
    (hw : WeylUnitCentralizerStatement _ C.P.toSplitPinning)
    (b : RegularParameter π ρ S) (X : ToralPoint D K) (hx : toralOrbit S X = b.val) :
    Nonempty (OrdinaryChart U b X) := by
  obtain ⟨z, hz, hu, _, -, -, -, -, g, hg, -⟩ := U.represents b X hx
  have hf := full_of_pinning C.P hw C.weylM z.ξ z.x z.tangent hu
  rw [← hg] at hf
  obtain ⟨⟨T, j, hm, hj⟩, hc⟩ := toralConjugation C.M C.P.torus C.P.inclusion
    (U.y b) g C.P.isMaximalTorus hf
  obtain ⟨c, hconj, -⟩ := hc T j hj
  obtain ⟨d, hd, -⟩ := (torusDuality F K T hm.1).1.2.2.1
  have : IsClosedImmersion j.hom.hom.left := hm.2.1
  let : IsAffine T.X.left := isAffine_of_isAffineHom j.hom.hom.left
  exact ⟨⟨hx, T, j, hj, hm, g, z, hz, hg, c, hconj, d, hd⟩⟩

variable (A : OrdinaryChart U b X)

/-- Restrict the pinned weight coordinates along conjugation by `g`. -/
def characters : D.X ≃ₗ[ℤ] geometricCharacters A.T :=
  C.L.weight.trans (chartPullback A.c)

/-- The corresponding root datum on the centralizer. -/
def datum := torusTransportRootDatum A.c.symm C.P.rootDatum

theorem geometric : IsGeometricDatum F K A.T C.M C.redM A.j A.datum := by
  let f := ((BG).obj C.M).innerIso (sectionOver K A.g)
  have h : (BG).map C.P.inclusion ≫ f.inv = CommGroupScheme.groupHom A.c.inv ≫ (BG).map A.j := by
    have h₀ : CommGroupScheme.groupHom A.c.inv ≫ CommGroupScheme.groupHom A.c.hom =
        𝟙 ((BC).obj C.P.torus).toGrp := congrArg Additive.toMul A.c.inv_hom_id
    have hc : CommGroupScheme.groupHom A.c.hom ≫ (BG).map C.P.inclusion =
        (BG).map A.j ≫ f.hom := A.conj
    rw [← cancel_mono f.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, ← hc, ← Category.assoc, h₀]
    exact (Category.id_comp ((BG).map C.P.inclusion)).symm
  exact C.P.isRootDatum.torusTransport A.c.symm f.symm h

/-- Integral coordinates dual to `characters`. -/
def cocharacters : D.Y ≃ₗ[ℤ] cocharacterLattice (baseChanged F K A.T) :=
  D.datum.flip.toPerfPair.trans (A.characters.symm.dualMap.trans A.datum.flip.toPerfPair.symm)

theorem coordinates (x : D.X) (y : D.Y) :
    A.datum.toLinearMap (A.characters x) (A.cocharacters y) = D.datum.toLinearMap x y := by
  have h : A.datum.flip.toPerfPair (A.cocharacters y) =
      A.characters.symm.dualMap (D.datum.flip.toPerfPair y) := LinearEquiv.apply_symm_apply _ _
  simpa using LinearMap.congr_fun h (A.characters x)

theorem pairing (x : D.X) (y : D.Y) :
    latticePairing _ (A.characters x) (A.cocharacters y) = D.datum.toLinearMap x y := by
  have h := A.coordinates x y
  rw [A.geometric.1] at h
  exact h

theorem coroot (i : C.P.rootIndex) :
    A.cocharacters (D.datum.coroot (C.L.index i)) = A.datum.coroot i := by
  apply A.datum.flip.toPerfPair.injective
  refine LinearMap.ext fun χ => ?_
  obtain ⟨x, rfl⟩ := A.characters.surjective χ
  change A.datum.toLinearMap (A.characters x) (A.cocharacters _) =
    A.datum.toLinearMap (A.characters x) (A.datum.coroot i)
  rw [A.coordinates, ← C.L.pairing]
  exact (torusTransportRootDatum_pairing A.c.symm C.P.rootDatum
    (C.L.weight x) (C.P.rootDatum.coroot i)).symm

theorem coroots :
    A.cocharacters '' (D.datum.coroot '' S) = Set.range A.datum.coroot := by
  ext y
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨i, hi⟩ := C.L.index.surjective ⟨a, ha⟩
    exact ⟨i, by rw [← A.coroot, hi]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨_, (C.L.index i).property, rfl⟩, A.coroot i⟩

def index : (U.family.data b).C → Coinvariants (torusAction F K A.T) :=
  ordinaryClass K C.M (U.y b) A.j A.hj (U.orbit b).A A.d

def character (κ : fixedDual (torusAction F K A.T)) : (U.family.data b).C → ℂ :=
  classWeight K C.M (U.y b) A.j A.hj (U.orbit b).A A.d κ⁻¹

theorem pinned (C : LocalLevi π ρ S) : PinnedChart S ρ π.proj C.P C.L.weight := by
  refine ⟨fun i => ⟨_, (C.L.index i).property, fun y => ?_⟩, C.levi.action⟩
  exact (DFunLike.congr_fun (C.L.reflection i).symm (C.L.weight y)).trans
    (C.L.conjugate_apply _ _)

theorem chart (ht : ConjugateToralChartStatement S ρ π.proj C.P C.L.weight) :
    ToralChart S ρ π.proj X A.characters := by
  refine ht (pinned C) A.T A.j A.hj.1 (sectionOver K A.g) A.c A.conj
    (U.y b).toMul A.z.ξ ?_ X ?_
  · rw [← kernelBaseChangeEquiv_symm_adjoint_extend C.M A.g (U.y b), A.hg]
    apply (Lie.kernelBaseChangeEquiv F K C.M K).injective
    rw [MulEquiv.apply_symm_apply]
    exact Lie.kernelBaseChangeEquiv_target C.P.inclusion A.z.ξ
  · intro χ
    rw [← C.L.coordinates_apply X χ, ← A.hz]
    exact A.z.tangent _

section Label

variable {k : Type*} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
  {P : LabelField π₀ π} {l : ToralLabel D (AlgebraicClosure k)}
  {x : ToralPoint D P.tame.tameField}
  (R : OrdinaryChart U b (P.tame.geometricPoint x))
  (ht : ConjugateToralChartStatement S ρ π.proj C.P C.L.weight)
  (hl : HasToralLabel P.grading.graded x l)

/-- The character and cocharacter coordinates over a prescribed tame lift. -/
def labelled : LabelledChart P ρ S l R.T :=
  ⟨x, hl, R.characters, R.chart ht, R.cocharacters, R.pairing⟩

theorem presents (H : OrdinaryKernelStatement.{u}) (hM : IsQuasiSplit C.M)
    (κ : fixedDual (torusAction F K R.T)) {χ : D.Y → ℂ}
    (hχ : ∀ y, ((κ⁻¹).val (Multiplicative.ofAdd (R.cocharacters y)) : ℂ) = χ y) :
    (R.labelled ht hl).Presents R.index (R.character κ) χ :=
  (R.labelled ht hl).presents_geometric H C.M hM (U.y b) R.hm.1 R.j R.hj R.hm R.datum
    R.geometric R.coroots R.d R.hd (U.orbit b).A κ hχ

theorem presents_one (H : OrdinaryKernelStatement.{u}) (hM : IsQuasiSplit C.M) :
    (R.labelled ht hl).Presents R.index (fun _ => 1) (fun _ => 1) :=
  (R.labelled ht hl).presents_one
    (isOrdinaryIndex («K» := SeparableClosure F) (D := D) H C.M hM (U.y b) R.T R.hm.1
      R.j R.hj R.hm R.datum R.geometric R.d R.hd (U.orbit b).A S R.cocharacters R.coroots)

end Label

end OrdinaryChart
end Langlands.Endoscopy.Weighted.LocalLieFamily

import Langlands.Global.AdelicTruncationCentralCovariance
import Langlands.Representation.Exponents.GeometricLemmaExponentTransfer

/-! # Central norm invariance of the weak constant-term remainder -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Fun" => AdelicGroupPoints F G → ℂ
local notation "P" => fam.P fam.top
local notation "Z" => fam.positiveSplitComponent fam.top

/-- The top split component maps onto the canonical positive split centre. -/
theorem exists_centralPoint_eq {z : AdelicGroupPoints F G}
    (hz : z ∈ RestrictionSplitCentre.canonicalSubgroup F G) : ∃ a : Z, fam.centralPoint a = z := by
  let incl := fam.l fam.top ≫ fam.p fam.top
  let : IsIso incl := fam.isIso_topLevi
  have hsplit : IsSplitComponent (fam.a fam.top ≫ incl) :=
    (fam.isCompatible fam.top).splitComponent.comp_iso (asIso incl)
  rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup hsplit] at hz
  obtain ⟨x, hx, he⟩ := hz
  let y := map F (fam.A fam.top).toGrp P (fam.a fam.top ≫ fam.l fam.top) x
  refine ⟨⟨y, x, hx, rfl⟩, ?_⟩
  change map F P G (fam.p fam.top) y = z
  rw [← map_comp_apply_of_hom, Category.assoc]
  exact he

/-- If a function has a unitary character on the canonical split centre, then the
difference of its constant term and its weak constant term has invariant norm there. -/
def WeakRemainderCentralNormStatement : Prop :=
  ∀ (J : Idx) {N d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (rho : MatrixRepresentation G (Fin N))
    (f w : Fun), fam.IsWeakConstantTerm hsmooth Kinf rho J f w →
    (∀ z : Z, ∃ c : ℂ, ‖c‖ = 1 ∧ fam.centralTranslate z f = c • f) →
    ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G, ∀ g,
      ‖fam.constantTerm J f (z * g) - w (z * g)‖ = ‖fam.constantTerm J f g - w g‖

/-- Both terms in the difference transform by the same central scalar. -/
theorem weakRemainderCentralNorm : fam.WeakRemainderCentralNormStatement := by
  classical
  intro J N d hsmooth Kinf rho f w hweak hcov z hz g
  obtain ⟨a, rfl⟩ := fam.exists_centralPoint_eq hz
  obtain ⟨c, hc, hf⟩ := hcov a
  have hw : w (g * fam.centralPoint a) = c * w g :=
    congrFun (fam.centralTranslate_weakConstantTerm J a hf hweak) g
  have ht : fam.constantTerm J f (g * fam.centralPoint a) = c * fam.constantTerm J f g := by
    obtain ⟨s, fcomp, hdec, _⟩ := hweak
    have hcomp := fam.centralTranslate_exponentComponent J a hf s fcomp hdec.sum_eq hdec.exponent
    rw [hdec.sum_eq]
    simp only [Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun mu hmu => congrFun (hcomp mu hmu) g
  rw [(fam.centralPoint_commute a g).eq, ht, hw, ← mul_sub, norm_mul, hc, one_mul]

attribute [local instance] isClosedImmersion_p

/-- The central character supplied by a continued Eisenstein family at an imaginary
parameter gives norm invariance of its weak constant-term remainder. -/
theorem norm_eisensteinWeakRemainder_central
    {I : Idx} {K : Subgroup (AdelicGroupPoints F G)}
    (hKI : IsIwasawaCompact (fam.p I) K)
    (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus (fam.A I).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    {φ : Fun} (hφ : IsSplitComponentEquivariant (fam.p I) (fam.l I) φ)
    (E : ComplexCharacterParameter F (fam.P I) → Fun)
    (D : Set (ComplexCharacterParameter F (fam.P I)))
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D)
    (hreg : ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKI.eisensteinSeries φ lam)
    (x : RealCharacterParameter F (fam.P I)) (hx : imaginaryParameter F (fam.P I) x ∈ D)
    (J : Idx) {N d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (rho : MatrixRepresentation G (Fin N))
    {w : Fun} (hweak : fam.IsWeakConstantTerm hsmooth Kinf rho J (E (imaginaryParameter F (fam.P I) x)) w) :
    ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G, ∀ g,
      let f := E (imaginaryParameter F (fam.P I) x)
      ‖fam.constantTerm J f (z * g) - w (z * g)‖ = ‖fam.constantTerm J f g - w g‖ := by
  apply fam.weakRemainderCentralNorm J hsmooth Kinf rho _ w hweak
  intro a
  exact ⟨_, fam.norm_truncationCentralFactor_imaginary I a x,
    fam.centralTranslate_eisensteinContinuation hKI r hA hT hφ E D hE hreg a hx⟩

end Langlands.Global.StandardParabolicFamily

import Langlands.Endoscopy.Weighted.GeometricIntegralForms
import Langlands.Endoscopy.Weighted.CocharacterPairing

/-! # Integral evaluation for a two-term complex of tori -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricIntegralForms
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open Principal LocalDuality CocharacterComplex LatticeExponential groupCohomology
open scoped _root_.CategoryTheory.MonObj

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {F K W N : Type} [Field F] [Field K] [Algebra F K] [Group W]
  [CommGroup N] [MulDistribMulAction W N]
  {T U T' U' : CommGroupScheme (Spec (CommRingCat.of F))}
  (π : W →* (K ≃ₐ[F] K)) (d : T ⟶ U)

/-- The cocharacter complex acted on through the given Galois map. -/
def lattices : CocharacterComplex W (Lattice F K T) (Lattice F K U) where
  act₀ := (torusAction F K T).comp π
  act₁ := (torusAction F K U).comp π
  d := post F K d
  equivariant w x := (cocharacterLattice.galoisRepresentation_postcompose F K d (π w) x).symm

theorem push_action (σ : K ≃ₐ[F] K) (u : Points F K T) :
    push F K d (GaloisPoint.conjugate F K T.toGrp σ u) =
      GaloisPoint.conjugate F K U.toGrp σ (push F K d u) := by
  change (_ ≫ u) ≫ (CommGroupScheme.groupHom d).hom.hom =
    _ ≫ u ≫ (CommGroupScheme.groupHom d).hom.hom
  rw [Category.assoc]

/-- Geometric complex with locally constant degree-zero cochains. -/
def points (K : Type) [Field K] [Algebra F K] (d : T ⟶ U) :
    TorusComplex (K ≃ₐ[F] K) (Points F K T) (Points F K U) where
  act₀ := MulDistribMulAction.toMulAut _ _
  act₁ := MulDistribMulAction.toMulAut _ _
  d := push F K d
  equivariant := push_action d
  regular := IsLocallyConstant

/-- A coefficient homomorphism commuting with the action through `π`. -/
structure Coefficients (π : W →* (K ≃ₐ[F] K)) (N : Type) [CommGroup N]
    [MulDistribMulAction W N] where
  val : Kˣ →* N
  eqv : ∀ w v, val (Units.map (π w).toMonoidHom v) = w • val v

variable {π} (c : Coefficients π N) (hT : IsSplitTorus (baseChanged F K T).toGrp)
  (hU : IsSplitTorus (baseChanged F K U).toGrp)

def value : Forms (Lattice F K T) ℤ →* Points F K T →* N :=
  MonoidHom.mk' (fun a => c.val.comp (evaluate F K T hT a)) (by
    intro a b
    apply MonoidHom.ext
    intro p
    simp only [MonoidHom.comp_apply, map_mul, MonoidHom.mul_apply])

theorem value_action (w : W) (a : Forms (Lattice F K T) ℤ) (u : Points F K T) :
    value c hT (formMap (torusAction F K T (π w⁻¹)).toAddMonoidHom a)
      (GaloisPoint.conjugate F K T.toGrp (π w) u) = w • value c hT a u := by
  change c.val (evaluate F K T hT _ _) = w • c.val (evaluate F K T hT a u)
  rw [map_inv, evaluate_action, c.eqv]

theorem value_post (a : Forms (Lattice F K U) ℤ) (u : Points F K T) :
    value c hT (formMap (post F K d) a) u = value c hU a (push F K d u) :=
  congrArg c.val (evaluate_post F K hT d hU a u)

/-- The two evaluations use the same coefficient homomorphism. -/
def evaluation : (lattices π d).Evaluation (points K d) π N where
  left := value c hT
  right := value c hU
  eq_left := value_action c hT
  eq_right := value_action c hU
  differential := value_post d c hT hU

variable {d} {d' : T' ⟶ U'} {a : T ⟶ T'} {b : U ⟶ U'}
  (sq : d ≫ b = a ≫ d')

theorem post_comp (f : T ⟶ U) (g : U ⟶ U') (x : Lattice F K T) :
    post F K g (post F K f x) = post F K (f ≫ g) x := by
  change (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f) ≫
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map g =
    x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map (f ≫ g)
  rw [Category.assoc, Functor.map_comp]

theorem push_comp (f : T ⟶ U) (g : U ⟶ U') (x : Points F K T) :
    push F K g (push F K f x) = push F K (f ≫ g) x := by
  change (x ≫ (CommGroupScheme.groupHom f).hom.hom) ≫ (CommGroupScheme.groupHom g).hom.hom =
    x ≫ (CommGroupScheme.groupHom (f ≫ g)).hom.hom
  rw [Category.assoc]
  rfl

def latticeMap (π : W →* (K ≃ₐ[F] K)) (sq : d ≫ b = a ≫ d') :
    (lattices π d).Map (lattices π d') where
  f₀ := post F K a
  f₁ := post F K b
  eq₀ w x := (cocharacterLattice.galoisRepresentation_postcompose F K a (π w) x).symm
  eq₁ w x := (cocharacterLattice.galoisRepresentation_postcompose F K b (π w) x).symm
  comm x := by
    change post F K b (post F K d x) = post F K d' (post F K a x)
    rw [post_comp, post_comp, sq]

def pointMap (K : Type) [Field K] [Algebra F K] (sq : d ≫ b = a ≫ d') :
    (points K d).Map (points K d') where
  f₀ := push F K a
  f₁ := push F K b
  eq₀ := push_action a
  eq₁ := push_action b
  comm x := by
    change push F K b (push F K d x) = push F K d' (push F K a x)
    rw [push_comp, push_comp, sq]
  regular _ hz := IsLocallyConstant.comp hz _

variable (hT' : IsSplitTorus (baseChanged F K T').toGrp)
  (hU' : IsSplitTorus (baseChanged F K U').toGrp)

theorem compatible : (evaluation d c hT hU).Compatible (evaluation d' c hT' hU')
    (pointMap K sq) (latticeMap π sq) :=
  ⟨value_post a c hT hT', value_post b c hU hU'⟩

variable [Module.Free ℤ (Lattice F K T)] [Module.Free ℤ (Lattice F K U)]
  [Module.Free ℤ (Lattice F K T')] [Module.Free ℤ (Lattice F K U')]
  {reg : (W → Dual (Lattice F K U)) → Prop} {reg' : (W → Dual (Lattice F K U')) → Prop}

/-- Pullback on dual points is adjoint to the geometric square for the
    logarithmic pairing with a common invariant. -/
theorem natural (inv : H2 (Rep.ofMulDistribMulAction W N) →+ Additive ℂˣ)
    (hr : ∀ z, reg' z → reg (dualMap (post F K b) ∘ z)) :
    TorusComplex.Natural (pointMap K sq) ((latticeMap π sq).dual (reg := reg) (reg' := reg') hr)
      (Evaluation.pairing inv (evaluation d c hT hU) reg)
      (Evaluation.pairing inv (evaluation d' c hT' hU') reg') :=
  (compatible c hT hU sq hT' hU').natural hr inv

end Langlands.Endoscopy.Weighted.GeometricIntegralForms

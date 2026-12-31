import Langlands.Stabilization.Geometric.ComponentLevels
import Langlands.AlgebraicGeometry.PointTopology.AffineProductRingTopologyProof

/-! # Integral levels in an algebraic family of comparisons -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry Filter
open scoped TensorProduct CategoryTheory.MonObj ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme Langlands.Global
open Langlands.Global.IntegralModelCompletions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

universe u

namespace Langlands.Global

/-- For each fixed regular function the values at the given points are integral
outside a finite set of places that is uniform in the point. The sets may be empty. -/
def UniformlyIntegralPoints (F : Type u) [Field F] [NumberField F]
    (X : Over (Spec (CommRingCat.of F))) [IsAffine X.left]
    (P : ∀ v : FinitePlace F, Set (RingPoint F X (FiniteCompletion F v))) : Prop :=
  ∀ a : AffineCoordinateRing F X, ∀ᶠ v : FinitePlace F in cofinite, ∀ p ∈ P v,
    affineSchemePointEquiv F X (FiniteCompletion F v) p a ∈ v.adicCompletionIntegers F

namespace UniformlyIntegralPoints

variable {F : Type u} [Field F] [NumberField F]
    {X Y Z : Over (Spec (CommRingCat.of F))}
    [IsAffine X.left] [IsAffine Y.left] [IsAffine Z.left]

private def ev (X : Over (Spec (CommRingCat.of F))) [IsAffine X.left]
    (A : Type u) [CommRing A] [Algebra F A] :
    RingPoint F X A ≃ (AffineCoordinateRing F X →ₐ[F] A) :=
  (affineSchemePointEquiv F X A).trans AlgPoint.algHomEquiv

omit [NumberField F] in
private theorem ev_changeRing {A B : Type u} [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] (φ : A →ₐ[F] B) (p : RingPoint F X A) :
    ev X B (p.changeRing φ) = φ.comp (ev X A p) := by
  unfold ev
  rw [Equiv.trans_apply, affineSchemePointEquiv_changeRing]
  rfl

omit [NumberField F] in
private theorem eval_binary (f : X ⨯ Y ⟶ Z) (a : AffineCoordinateRing F Z) :
    ∃ b : AffineCoordinateRing F X ⊗[F] AffineCoordinateRing F Y,
      ∀ (A : Type u) [CommRing A] [Algebra F A] (p : RingPoint F X A) (q : RingPoint F Y A),
        ev Z A (prod.lift p q ≫ f) a =
          Algebra.TensorProduct.productMap (ev X A p) (ev Y A q) b := by
  let B := AffineCoordinateRing F X ⊗[F] AffineCoordinateRing F Y
  let x := (ev X B).symm Algebra.TensorProduct.includeLeft
  let y := (ev Y B).symm Algebra.TensorProduct.includeRight
  refine ⟨ev Z B (prod.lift x y ≫ f) a, ?_⟩
  intro A _ _ p q
  let φ : B →ₐ[F] A := Algebra.TensorProduct.productMap (ev X A p) (ev Y A q)
  have hx : x.changeRing φ = p := by
    apply (ev X A).injective
    rw [ev_changeRing, show ev X B x = Algebra.TensorProduct.includeLeft from
      (ev X B).apply_symm_apply _]
    exact Algebra.TensorProduct.productMap_left _ _
  have hy : y.changeRing φ = q := by
    apply (ev Y A).injective
    rw [ev_changeRing, show ev Y B y = Algebra.TensorProduct.includeRight from
      (ev Y B).apply_symm_apply _]
    exact Algebra.TensorProduct.productMap_right _ _
  have he : RingPoint.changeRing φ (show RingPoint F Z B from prod.lift x y ≫ f) =
      (prod.lift p q ≫ f : ringTest F A ⟶ Z) := by
    unfold RingPoint.changeRing at hx hy ⊢
    rw [← Category.assoc, prod.comp_lift, hx, hy]
  exact (congrArg (fun e : AffineCoordinateRing F Z →ₐ[F] A => e a)
    ((congrArg (ev Z A) he).symm.trans (ev_changeRing φ _)))

/-- Evaluation after a morphism of two variables preserves uniform integrality.
All choices of both variables at a good place are covered simultaneously. -/
theorem binary
    {P : ∀ v : FinitePlace F, Set (RingPoint F X (FiniteCompletion F v))}
    {Q : ∀ v : FinitePlace F, Set (RingPoint F Y (FiniteCompletion F v))}
    (hP : UniformlyIntegralPoints F X P) (hQ : UniformlyIntegralPoints F Y Q)
    (f : X ⨯ Y ⟶ Z) (a : AffineCoordinateRing F Z) :
    ∀ᶠ v : FinitePlace F in cofinite, ∀ p ∈ P v, ∀ q ∈ Q v,
      affineSchemePointEquiv F Z (FiniteCompletion F v) (prod.lift p q ≫ f) a ∈
        v.adicCompletionIntegers F := by
  obtain ⟨b, hb⟩ := eval_binary f a
  suffices h : ∀ᶠ v : FinitePlace F in cofinite, ∀ p ∈ P v, ∀ q ∈ Q v,
      Algebra.TensorProduct.productMap (ev X (FiniteCompletion F v) p)
        (ev Y (FiniteCompletion F v) q) b ∈ v.adicCompletionIntegers F by
    filter_upwards [h] with v hv p hp q hq
    change ev Z (FiniteCompletion F v) (prod.lift p q ≫ f) a ∈ _
    rw [hb]
    exact hv p hp q hq
  clear hb
  induction b using TensorProduct.inductionOn with
  | tmul x y =>
    filter_upwards [hP x, hQ y] with v hx hy p hp q hq
    rw [Algebra.TensorProduct.productMap_apply_tmul]
    exact (v.adicCompletionIntegers F).mul_mem _ _ (hx p hp) (hy q hq)
  | add x y hx hy =>
    filter_upwards [hx, hy] with v h₁ h₂ p hp q hq
    rw [map_add]
    exact (v.adicCompletionIntegers F).add_mem _ _ (h₁ p hp q hq) (h₂ p hp q hq)

end UniformlyIntegralPoints

end Langlands.Global

namespace Langlands.Stabilization.Geometric.ComponentLocalization

variable {F : Type u} [Field F] [NumberField F]
    {T : Over (Spec (CommRingCat.of F))} (C C' : Component F)

/-- Specialize a family of maps at a local parameter, on coefficient points. -/
def specialize (f : T ⨯ C.G.X ⟶ C'.G.X) {v : FinitePlace F}
    (p : RingPoint F T (FiniteCompletion F v)) (x : FinitePlaceGroupPoints F C.G v) :
    FinitePlaceGroupPoints F C'.G v :=
  prod.lift p x ≫ f

variable [IsAffine T.left]
    {P : ∀ v : FinitePlace F, Set (RingPoint F T (FiniteCompletion F v))}

private theorem eventually_specialize_mem_model
    (S : Finset (FinitePlace F)) (M : IntegralModel ((S : Set (FinitePlace F)).integer F) F C'.G)
    (hP : UniformlyIntegralPoints F T P)
    (f : T ⨯ C.G.X ⟶ C'.G.X) :
    ∀ᶠ v : FinitePlace F in cofinite, ∀ p ∈ P v, ∀ x ∈ C.coefficientLevel v,
      specialize C C' f p x ∈ C'.coefficientLevel v := by
  let := C.reductive.isAffineHom
  let := C.reductive.smooth
  let := C'.reductive.isAffineHom
  let := C'.reductive.smooth
  let := isAffine_of_isAffineHom C.G.X.hom
  let := isAffine_of_isAffineHom C'.G.X.hom
  let Q : ∀ v : FinitePlace F, Set (RingPoint F C.G.X (FiniteCompletion F v)) :=
    fun v => {x | x ∈ C.coefficientLevel v}
  have hQ : UniformlyIntegralPoints F C.G.X Q := by
    intro a
    filter_upwards [FiniteTypeIntegralFamily.eventually_uniform_integral F C.G a]
      with v hv x hx
    change GaloisPoint.coordinates F C.G (FiniteCompletion F v) x a ∈ _
    rw [GaloisPoint.coordinates_apply]
    exact hv x hx
  have hS : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  have h : ∀ᶠ v : FinitePlace F in cofinite,
      ∀ a ∈ integralPointTestSet ((S : Set (FinitePlace F)).integer F) M.group.X,
      ∀ p ∈ P v, ∀ x ∈ Q v,
        affineSchemePointEquiv F C'.G.X (FiniteCompletion F v) (prod.lift p x ≫ f)
          (M.genericCoordinate a) ∈ v.adicCompletionIntegers F :=
    (eventually_all_finset _).mpr fun a _ => hP.binary hQ f (M.genericCoordinate a)
  filter_upwards [hS, h, eventually_subgroup_eq F S M]
    with v hv ha he p hp x hx
  change specialize C C' f p x ∈ FiniteTypeIntegralFamily.subgroup F C'.G v
  rw [he hv, mem_subgroup_iff_testSet]
  intro a hmem
  rw [← GaloisPoint.coordinates_apply]
  exact ha a hmem p hp x hx

/-- Uniform integrality of the parameters suffices for one inclusion of levels.
The morphism need not respect the group law. -/
theorem eventually_specialize_mem (hP : UniformlyIntegralPoints F T P)
    (f : T ⨯ C.G.X ⟶ C'.G.X) :
    ∀ᶠ v : FinitePlace F in cofinite, ∀ p ∈ P v, ∀ x ∈ C.coefficientLevel v,
      specialize C C' f p x ∈ C'.coefficientLevel v := by
  let A := IntegralModel.ArithmeticSpreading.reductiveModelData F
    genericReductivitySpreading C'.G C'.reductive
  exact eventually_specialize_mem_model C C' A.places A.model hP f

/-- Two regular maps in opposite directions give the same transported subgroup
whenever they compute the two comparisons on local points. -/
theorem eventually_level_heq_of_family (hP : UniformlyIntegralPoints F T P)
    (f : T ⨯ C.G.X ⟶ C'.G.X) (g : T ⨯ C'.G.X ⟶ C.G.X) :
    ∀ᶠ v : FinitePlace F in cofinite, ∀ p ∈ P v,
      ∀ {D D' : Component (AtPlace F (.inr v))} (b : ComponentLocalization C D)
        (b' : ComponentLocalization C' D'), D = D' →
        (∀ x, HEq (b'.fromPlaceEquiv (specialize C C' f p x)) (b.fromPlaceEquiv x)) →
        (∀ y, HEq (b.fromPlaceEquiv (specialize C' C g p y)) (b'.fromPlaceEquiv y)) →
        HEq b.level b'.level := by
  filter_upwards [eventually_specialize_mem C C' hP f, eventually_specialize_mem C' C hP g]
    with v hf hg p hp D D' b b' e h h'
  subst D'
  apply heq_of_eq
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hf p hp x hx, eq_of_heq (h x)⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, hg p hp y hy, eq_of_heq (h' y)⟩

/-- A partially defined family of parameters suffices. Each regular function
may have its own finite exceptional set. -/
theorem eventually_level_eq_of_family
    (f : T ⨯ C.G.X ⟶ C'.G.X) (g : T ⨯ C'.G.X ⟶ C.G.X)
    {S : Set (FinitePlace F)}
    (t : ∀ v : FinitePlace F, v ∈ S → RingPoint F T (FiniteCompletion F v))
    (ht : ∀ a : Γ(T.left, ⊤), ∀ᶠ v : FinitePlace F in cofinite, ∀ hv : v ∈ S,
      letI := FiniteCompletion.valuativeRel v
      affineSchemePointEquiv F T (FiniteCompletion F v) (t v hv) a ∈ 𝒪[FiniteCompletion F v]) :
    ∀ᶠ v : FinitePlace F in cofinite, ∀ hv : v ∈ S,
      ∀ {D : Component (AtPlace F (.inr v))} (b : ComponentLocalization C D)
        (b' : ComponentLocalization C' D),
        (∀ x, b'.fromPlaceEquiv (specialize C C' f (t v hv) x) = b.fromPlaceEquiv x) →
        (∀ y, b.fromPlaceEquiv (specialize C' C g (t v hv) y) = b'.fromPlaceEquiv y) →
        b.level = b'.level := by
  let P := fun v => Set.range (t v)
  have hP : UniformlyIntegralPoints F T P := by
    intro a
    filter_upwards [ht a] with v h p hp
    obtain ⟨hv, rfl⟩ := hp
    exact (FiniteCompletion.mem_canonicalIntegers_iff v _).mp (h hv)
  filter_upwards [eventually_level_heq_of_family C C' hP f g] with v h hv D b b' hf hg
  exact eq_of_heq (h (t v hv) ⟨hv, rfl⟩ b b' rfl
    (fun x => heq_of_eq (hf x)) (fun y => heq_of_eq (hg y)))

end Langlands.Stabilization.Geometric.ComponentLocalization

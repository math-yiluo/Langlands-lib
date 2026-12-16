import Langlands.Covering.KazhdanPatterson.KPTraceFiniteCut
import Langlands.Covering.KazhdanPatterson.KPTraceEllipticSupport
import Langlands.Covering.KazhdanPatterson.KPComplexLiftHeight
import Langlands.BaseChange.AuxiliaryWeylIntegral

/-! # Simultaneous removal for compact adelic sets modulo scalars -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open Global TraceFormula JacquetLanglands BaseChange BaseChange.AuxiliaryTransfer
open GeneralLinear (scalar)
open KTheory GlobalClassFieldTheory.Reciprocity
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

private theorem continuous_weylRing {R : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] : Continuous (weylDiscriminantRing (R := R) (n := m)) := by
  apply (continuous_matrix_charpoly_coeff m).comp (f := adMat)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact ((Units.continuous_val.matrix_elem i.1 j.1).mul
    ((Units.continuous_val.comp continuous_inv).matrix_elem j.2 i.2)).sub continuous_const

private theorem eval_scalar (v : KTheory.NumberFieldPlace K) (z : Ideles K) :
    kpAdelicGLEval m v (AdelicGL.scalar K m z) =
      scalar (Units.map (kpAdeleEval v).toMonoidHom z) := by
  change Matrix.GeneralLinearGroup.map (kpAdeleEval v) (Matrix.GeneralLinearGroup.scalar (Fin m) z) = _
  rw [Matrix.GeneralLinearGroup.map_scalar]
  rfl

/-- The Weyl discriminant of an adelic scalar translate of a rational orbit
is the principal adele of the original discriminant. -/
theorem kpTrace_adelic_discriminant (x : RationalGL K m) (z : Ideles K) (a : AdelicGL K m) :
    weylDiscriminantRing (AdelicGL.scalar K m z * (a⁻¹ * AdelicGL.rational K m x * a)) =
      algebraMap K (Adeles K) (weylDiscriminant x) := by
  apply kpAdele_ext
  intro v
  rw [map_weylDiscriminantRing, ← weylDiscriminant_eq_ring, kpAdeleEval_algebraMap,
    map_weylDiscriminant]
  change weylDiscriminant (kpAdelicGLEval m v _) = _
  have hc := weylDiscriminant_conj (kpAdelicGLEval m v a)⁻¹
    (kpAdelicGLEval m v (AdelicGL.rational K m x))
  rw [inv_inv] at hc
  rw [map_mul, eval_scalar, weylDiscriminant_scalar_mul, map_mul, map_mul, map_inv, hc,
    kpAdelicGLEval_rational]

/-- A compact adelic set meets scalar translates of rational conjugacy classes
with only finitely many different rational Weyl discriminants. -/
theorem kpTrace_finite_discriminants {Ω : Set (AdelicGL K m)} (hΩ : IsCompact Ω) :
    {b : K | algebraMap K (Adeles K) b ∈ weylDiscriminantRing '' Ω}.Finite := by
  let d : K → principalAdeles K := fun x => ⟨algebraMap K (Adeles K) x, x, rfl⟩
  have hi : Function.Injective d := fun x y h =>
    NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers K) K (congrArg Subtype.val h)
  let : DiscreteTopology (principalAdeles K) := principalAdeles_discreteTopology K
  have h := (principalAdeles_isClosed K).isClosedEmbedding_subtypeVal.isCompact_preimage
    (hΩ.image continuous_weylRing)
  exact (h.finite_of_discrete.preimage (f := d) hi.injOn)


/-- Choose the local removal using just a compact adelic set. Regularity may
be checked at a different finite place for each element. -/
def KPTraceCompactRemovalStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r n : ℕ) [NeZero n] (c : ℤ)
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ (r+1) c)
    (v : Global.FinitePlace K) (q : C.Component v) (Ω : Set (AdelicGL K (r+1))), IsCompact Ω →
    ∃ U : Set (C.tracePlace q).Lin, (C.tracePlace q).Removal U ∧
      ∀ (x : RationalGL K (r+1)) (z : Ideles K) (a : AdelicGL K (r+1)),
        let g := AdelicGL.scalar K (r+1) z * (a⁻¹ * AdelicGL.rational K (r+1) x * a)
        g ∈ Ω → (∃ w : Global.FinitePlace K, IsRegularSemisimple (kpAdelicGLEval (r+1) (.inl w) g)) →
        kpAdelicGLEval (r+1) (.inl v) g ∉ U → IsRegularElliptic x

set_option maxHeartbeats 800000 in
theorem kpTraceCompactRemoval : KPTraceCompactRemovalStatement := by
  intro K _ _ r n _ c hζ C v q Ω hΩ
  let T := {b : K | algebraMap K (Adeles K) b ∈ weylDiscriminantRing '' Ω}
  let φ := algebraMap K (placeCompletion K (.inl v))
  obtain ⟨U,h,hU,_⟩ := KPTracePlace.finiteCut r n c (C.tracePlace q) (φ '' T)
    ((kpTrace_finite_discriminants hΩ).image φ)
  refine ⟨U,h,?_⟩
  rintro x z a g hg ⟨w,hw⟩ hn
  have hd (t : KTheory.NumberFieldPlace K) : weylDiscriminant (kpAdelicGLEval (r+1) t g) =
      algebraMap K (placeCompletion K t) (weylDiscriminant x) := by
    rw [← kpAdeleEval_algebraMap, ← kpTrace_adelic_discriminant x z a, map_weylDiscriminantRing,
      ← weylDiscriminant_eq_ring]
    rfl
  have hx : weylDiscriminant x ≠ 0 := by
    obtain ⟨b,hb⟩ := det_ordinaryWeylDifferential _ hw
    intro h0
    apply b.ne_zero
    rw [hb, hd, h0, map_zero]
  have hr : IsRegularSemisimple (kpAdelicGLEval (r+1) (.inl v) g) :=
    kpRegular_of_discriminant (by rw [hd]; exact (map_ne_zero_iff φ φ.injective).mpr hx)
  have he := hU _ hr ⟨_,⟨g,hg,kpTrace_adelic_discriminant x z a⟩,(hd (.inl v)).symm⟩ hn
  change IsRegularElliptic (kpAdelicGLEval (r+1) (.inl v) g) at he
  unfold g at he
  rw [map_mul, eval_scalar, kpTrace_elliptic_scalar_iff, map_mul, map_mul, map_inv,
    BaseChange.isRegularElliptic_conj_iff, kpAdelicGLEval_rational] at he
  exact TraceFormula.isRegularElliptic_of_map (r+1) _ x he

end Langlands.KazhdanPatterson

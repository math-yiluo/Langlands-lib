import Langlands.Endoscopy.Rigid.Global.Gerbe
import Langlands.Endoscopy.Rigid.Global.Localization

/-! # Localizing maps from compatible extension classes

We spell out the cochain construction of the dotted arrow in Kaletha,
*Global rigid inner forms*, (3.20), given the equality of local classes
used there. The local section may be unnormalized.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois

universe u

section Compact

variable {K M : Type u} [Field K] [Field M] [Algebra K M] [IsGalois K M]

private theorem levelU_finite (i : Level K M) : Finite (LevelU i) := by
  let f : levelR i → (i.Quot → rootsOfUnity (i.order : ℕ) M) :=
    fun a τ => ⟨a.val τ, a.property τ⟩
  have : Finite (levelR i) := Finite.of_injective f fun a b h =>
    Subtype.ext (funext fun τ => congrArg Subtype.val (congrFun h τ))
  exact Finite.of_surjective (QuotientGroup.mk : levelR i → LevelU i) QuotientGroup.mk_surjective

private theorem compact_local_band : CompactSpace (U K M) := by
  have (i : Level K M) : Finite (LevelU i) := levelU_finite i
  have hc : IsClosed (uSubgroup K M : Set (∀ i : Level K M, LevelU i)) := by
    change IsClosed {x : ∀ i : Level K M, LevelU i | ∀ i j (h : i ≤ j), transitionU h (x j) = x i}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h =>
      isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply j)) (continuous_apply i)
  exact isCompact_iff_compactSpace.mp hc.isCompact

end Compact

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} (v : Place F) (E : PExtension ι)
  (W : UExtension (Completion v) (AlgebraicClosure (Completion v)))

/-- Continuous sections and a cochain witnessing equality of the transported
local factor set and the restriction of the global one. -/
structure LocalComparison where
  s : Gal(AlgebraicClosure (Completion v)/Completion v) → W.carrier
  continuous_s : Continuous s
  proj_s : ∀ σ, W.proj (s σ) = σ
  c : Gal(AlgebraicClosure (Completion v)/Completion v) →
    Gal(AlgebraicClosure (Completion v)/Completion v) → U (Completion v) (AlgebraicClosure (Completion v))
  factor_s : ∀ σ τ, W.incl (c σ τ) = s σ * s τ * (s (σ * τ))⁻¹
  t : Gal(AlgebraicClosure F/F) → E.carrier
  continuous_t : Continuous t
  proj_t : ∀ σ, E.proj (t σ) = σ
  d : BandCocycle ι
  factor_t : ∀ σ τ, t σ * t τ * (t (σ * τ))⁻¹ = E.incl (d.val (σ, τ))
  b : Gal(AlgebraicClosure (Completion v)/Completion v) → P ι (AlgebraicClosure F)
  continuous_b : Continuous b
  compatible : ∀ σ τ, geometricLocalization ι v (c σ τ) * b (σ * τ) =
    b σ * (decomp ι v σ • b τ) * d.val (decomp ι v σ, decomp ι v τ)

namespace LocalComparison

variable {v E W} (C : LocalComparison v E W)

/-- The lift of the decomposition map adjusted by the comparison cochain. -/
def lift (σ : Gal(AlgebraicClosure (Completion v)/Completion v)) : E.carrier :=
  E.incl (C.b σ) * C.t (decomp ι v σ)

theorem continuous_lift : Continuous C.lift :=
  (E.incl.continuous.comp C.continuous_b).mul (C.continuous_t.comp (decomp ι v).continuous)

theorem proj_lift (σ) : E.proj (C.lift σ) = decomp ι v σ := by
  rw [lift, map_mul, E.proj_incl, one_mul, C.proj_t]

private theorem move (e : E.carrier) (p : P ι (AlgebraicClosure F)) :
    e * E.incl p = E.incl (E.proj e • p) * e := by
  rw [← E.conj_incl, inv_mul_cancel_right]

theorem lift_mul (σ τ) : C.lift σ * C.lift τ =
    E.incl (geometricLocalization ι v (C.c σ τ)) * C.lift (σ * τ) := by
  unfold lift
  rw [map_mul (decomp ι v), ← mul_assoc, mul_assoc (E.incl _), move, C.proj_t,
    ← mul_assoc (E.incl (geometricLocalization ι v _)), ← map_mul E.incl, C.compatible,
    map_mul E.incl, map_mul E.incl, ← C.factor_t, mul_assoc (_ * _) (_ * _ * _⁻¹),
    inv_mul_cancel_right]
  simp only [mul_assoc]

private theorem exists_coord : ∃ q : W.carrier → U (Completion v) (AlgebraicClosure (Completion v)),
    Continuous q ∧ ∀ w, W.incl (q w) = w * (C.s (W.proj w))⁻¹ := by
  have hm (w : W.carrier) : w * (C.s (W.proj w))⁻¹ ∈ W.incl.range := by
    rw [W.range_incl, MonoidHom.mem_ker, map_mul, map_inv, C.proj_s, mul_inv_cancel]
  choose q hq using (show ∀ w, ∃ u, W.incl u = w * (C.s (W.proj w))⁻¹ from hm)
  have : CompactSpace (U (Completion v) (AlgebraicClosure (Completion v))) := compact_local_band
  refine ⟨q, ?_, hq⟩
  apply (W.continuous_incl.isClosedEmbedding W.injective_incl).isEmbedding.continuous_iff.mpr
  rw [show W.incl ∘ q = fun w => w * (C.s (W.proj w))⁻¹ from funext hq]
  exact continuous_id.mul (C.continuous_s.comp W.continuous_proj).inv

/-- Kernel coordinate in `w = incl (coord w) * s (proj w)`. -/
def coord : W.carrier → U (Completion v) (AlgebraicClosure (Completion v)) := C.exists_coord.choose

theorem continuous_coord : Continuous C.coord := C.exists_coord.choose_spec.1

theorem incl_coord (w) : W.incl (C.coord w) = w * (C.s (W.proj w))⁻¹ :=
  C.exists_coord.choose_spec.2 w

theorem coord_mul (w w') : C.coord (w * w') =
    C.coord w * (W.proj w • C.coord w') * C.c (W.proj w) (W.proj w') := by
  apply W.injective_incl
  have hm : W.incl (W.proj w • C.coord w') =
      C.s (W.proj w) * W.incl (C.coord w') * (C.s (W.proj w))⁻¹ := by
    rw [W.conj_incl, C.proj_s]
  rw [map_mul W.incl, map_mul W.incl, hm, C.factor_s, C.incl_coord, C.incl_coord,
    C.incl_coord, map_mul W.proj]
  group

/-- The homomorphism between extensions determined by the two sections and cochain. -/
def hom : W.carrier →ₜ* E.carrier :=
  let f (w) := E.incl (geometricLocalization ι v (C.coord w)) * C.lift (W.proj w)
  have hm (w w') : f (w * w') = f w * f w' := by
    unfold f
    rw [C.coord_mul, map_mul W.proj, map_mul (geometricLocalization ι v),
      map_mul (geometricLocalization ι v), geometricLocalization_smul, map_mul E.incl,
      map_mul E.incl, ← mul_assoc (_ * C.lift _) (E.incl _) (C.lift _),
      mul_assoc _ (C.lift _) (E.incl _), move (C.lift (W.proj w)), C.proj_lift,
      mul_assoc (_ * _) (E.incl _),
      ← C.lift_mul]
    simp only [mul_assoc]
  { toFun := f
    map_one' := mul_left_cancel (show f 1 * f 1 = f 1 * 1 by rw [← hm, one_mul, mul_one])
    map_mul' := hm
    continuous_toFun := (E.incl.continuous.comp ((geometricLocalization ι v).continuous.comp
      C.continuous_coord)).mul (C.continuous_lift.comp W.continuous_proj) }

theorem hom_apply (w) : C.hom w =
    E.incl (geometricLocalization ι v (C.coord w)) * C.lift (W.proj w) := rfl

theorem hom_incl (x) : C.hom (W.incl x) = E.incl (geometricLocalization ι v x) := by
  have h : C.coord (W.incl x) = x * C.coord 1 := by
    apply W.injective_incl
    rw [C.incl_coord, map_mul, C.incl_coord, W.proj_incl, map_one, one_mul]
  calc
    _ = E.incl (geometricLocalization ι v x) * C.hom 1 := by
      rw [C.hom_apply, C.hom_apply, h, W.proj_incl, map_one W.proj,
        map_mul (geometricLocalization ι v), map_mul E.incl, mul_assoc]
    _ = _ := by rw [map_one, mul_one]

/-- The localizing map of (3.20) obtained from the factor set comparison. -/
def localizingMap : LocalizingMap v E W where
  map := C.hom
  proj_map w := by rw [C.hom_apply, map_mul, E.proj_incl, one_mul, C.proj_lift]
  map_incl := C.hom_incl

end LocalComparison

end Langlands.Endoscopy.Rigid.Global

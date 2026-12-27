import Langlands.Stabilization.Elliptic.AdelicTorusSingle
import Langlands.Stabilization.Elliptic.AdelicTorusDescent
import Langlands.Stabilization.Elliptic.TorusLocalCocharacter
import Langlands.Stabilization.Elliptic.TorusPlacePairing
import Langlands.ClassFieldTheory.Global.RealFundamentalClassProof

/-! # Comparison of the single-place adelic transfer with the real torus pairing -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry NumberField IsDedekindDomain Multiplicative
open scoped CategoryTheory.MonObj Classical IntermediateField

namespace Langlands.Stabilization.Elliptic.TorusTransfer

open Global GroupScheme Galois GaloisCohomology Endoscopy Endoscopy.LocalDuality
open TransferFactor.Global LocalTorusComparison ClassFieldTheory.Global
open cocharacterLattice

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 55000

variable (F : Type) [Field F] [NumberField F]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (hT : IsTorus T.toGrp)

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

section Local

variable (L : Type) [Field L] [Algebra F L] (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)
local notation "M" => AlgebraicClosure L
local notation "H" => Gal(AlgebraicClosure L/L)
local notation "U" => atField F L T

/-- An intrinsic representative of the projected cochain determines its local component
in decomposition coordinates. -/
theorem local_of_intrinsic_projected (p : Adeles F →ₐ[F] L)
    (b : Γ → OverAdeles F T.toGrp) (y : LocalTorusH1 F L T)
    (z : TwistedConjugacy.Cocycle H (Lie.AffinePoints (U).toGrp M))
    (hz : IsLocallyConstant z.val) (hy : lcClass z hz = classEquiv F L T y)
    (he : ∀ s, pointEquiv F L T (projected F T L p j b s) = z.val s) :
    IsLocalComponent F L T p j b y := by
  let e := (pointEquiv F L T).symm.toMonoidHom
  have heq (s : H) (a : Lie.AffinePoints (U).toGrp M) : e (s • a) = s • e a := by
    apply (pointEquiv F L T).injective
    rw [pointEquiv_smul]
    simp [e]
  refine local_of_projected F T L p j b y (mapCocycle e heq z) (hz.comp e) ?_ ?_
  · exact (classEquiv F L T).symm_apply_eq.mpr hy
  · intro s
    exact (pointEquiv F L T).eq_symm_apply.mpr (he s)

variable (E : Type) [Field E] [Algebra F E] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)] [IsGalois F E]
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
local notation "D" => MonoidHom.comp (AlgEquiv.restrictNormalHom E) (decompositionMonoidHom L j)
local notation "X" => cocharacterLattice (TorusPointsTensorGalois.baseChanged L M U)
local notation "A" => chart F L T j hT
local notation "B" => towerExtension F E K T

private theorem lift_norm_aux {I V W P : Type} [Group I] [Fintype I]
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup P] [Module ℤ W] [Module ℤ P]
    (ρ : I → V → V) (τ : Representation ℤ I W) (π : Representation ℤ I P)
    (e : V →+ W) (he : Function.Bijective e) (D' : τ.Equiv π)
    (h : ∀ s x, e (ρ s x) = τ s (e x)) (u : P) (hu : (∑ s, π s u) = 0) :
    ∃ x, D' (e x) = u ∧ (∑ s, ρ s x) = 0 := by
  obtain ⟨v, rfl⟩ := D'.surjective u
  obtain ⟨x, rfl⟩ := he.surjective v
  refine ⟨x, rfl, ?_⟩
  apply he.injective
  apply D'.injective
  rw [map_sum, map_sum, map_zero, map_zero, ← hu]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h]
  exact LinearMap.congr_fun (D'.isIntertwining' s) (e x)

include hs in
private theorem lift_norm_zero [Fintype H] (u : X)
    (hu : (∑ s : H, torusAction L M U s u) = 0) :
    ∃ x : lattice F T E, A (B x) = u ∧
      (∑ s : H, galoisRepresentation F E T (D s) x) = 0 := by
  refine lift_norm_aux (fun s => galoisRepresentation F E T (D s))
    ((geometricAction F T).comp (decompositionMonoidHom L j)) (torusAction L M U)
    B (towerExtension_bijective F E K T hs) A (fun s x => ?_) u hu
  let σ := decompositionMonoidHom L j s
  exact towerExtension_galois F E K T hs (σ.restrictNormal E) σ
    (fun a => (σ.restrictNormal_commutes E a).symm) x

omit [IsGalois F E] in
private theorem eval_atEmbedding (x : lattice F T E) (u : Mˣ) :
    pointEquiv F L T (atEmbedding F T E L j x u) = evalTop L M U (A (B x)) u :=
  pointEquiv_value F E L T j hT x u

private theorem sign_eval (S : CommGroupScheme (Spec (CommRingCat.of L)))
    (u : cocharacterLattice (TorusPointsTensorGalois.baseChanged L M S))
    (y : TorusH1 L M S) (hy : RealSign.Represents L S u y) :
    ∃ (z : TwistedConjugacy.Cocycle H (Lie.AffinePoints S.toGrp M))
      (hz : IsLocallyConstant z.val), lcClass z hz = y ∧
      ∀ s, z.val s = if s = 1 then 1 else evalTop L M S u (-1) := hy

private theorem local_of_sign_projection (u : X) (a : LocalPoints F L T)
    (ha : pointEquiv F L T a = evalTop L M U u (-1)) (y : LocalTorusH1 F L T)
    (hy : RealSign.Represents L U u (classEquiv F L T y))
    (p : Adeles F →ₐ[F] L) (b : Γ → OverAdeles F T.toGrp)
    (hp : ∀ s, projected F T L p j b s = if s = 1 then 1 else a) :
    IsLocalComponent F L T p j b y := by
  obtain ⟨z, hz, hc, he⟩ := sign_eval L U u _ hy
  refine local_of_intrinsic_projected F T L j p b y z hz hc fun s => ?_
  rw [hp, he]
  split
  · exact map_one _
  · exact ha

private theorem unpack_sign (S : CommGroupScheme (Spec (CommRingCat.of L)))
    (χ : fixedDual (torusAction L M S)) (y : TorusH1 L M S) (d : ℂˣ)
    (hy : HasInfiniteTorusValue L S χ y d) :
    ∃ (_ : Fintype H) (u : cocharacterLattice (TorusPointsTensorGalois.baseChanged L M S)),
      (∑ s : H, torusAction L M S s u) = 0 ∧ χ.val (ofAdd u) = d ∧
        RealSign.Represents L S u y := hy

include hs in
private theorem lift_sign (κ : fixedDual (geometricAction F T)) (χ : fixedDual (torusAction L M U))
    (hχ : ∀ v, χ.val (ofAdd (A v)) = κ.val (ofAdd v))
    (y : LocalTorusH1 F L T) (d : ℂˣ)
    (hy : HasInfiniteTorusValue L U χ (classEquiv F L T y) d) :
    ∃ (_ : Fintype H) (x : lattice F T E),
      (∑ s : H, galoisRepresentation F E T (D s) x) = 0 ∧ κ.val (ofAdd (B x)) = d ∧
      ∀ (p : Adeles F →ₐ[F] L) (b : Γ → OverAdeles F T.toGrp),
        (∀ s, projected F T L p j b s = if s = 1 then 1 else atEmbedding F T E L j x (-1)) →
        IsLocalComponent F L T p j b y := by
  obtain ⟨i, u, hn, hd, hz⟩ := unpack_sign L U χ _ d hy
  obtain ⟨x, hx, hnorm⟩ := lift_norm_zero F T hT L j E hs u hn
  rw [← hx] at hd hz
  exact ⟨i, x, hnorm, (hχ (B x)).symm.trans hd,
    local_of_sign_projection F T L j (A (B x)) (atEmbedding F T E L j x (-1))
      (eval_atEmbedding F T hT L j E x (-1)) y hz⟩

end Local

include hT in
private theorem split_with_sign (w : NumberField.InfinitePlace F) (hw : w.IsReal) :
    ∃ E : AdelicLocalization.Level F,
      IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp ∧
      ∃ r : E, r ^ 2 = -1 := by
  obtain ⟨i, hi⟩ := exists_sq_eq_neg_one («K» := F) (Ω := K)
  have hdeg : Module.finrank F F⟮i⟯ = 2 := finrank_adjoin_sqrt_neg_one ⟨w, hw⟩ hi
  have : Module.Finite F F⟮i⟯ := Module.finite_of_finrank_eq_succ hdeg
  have : Algebra.IsQuadraticExtension F F⟮i⟯ := ⟨hdeg⟩
  have : IsGalois F F⟮i⟯ := inferInstance
  let D : AdelicLocalization.Level F := .mk F⟮i⟯
  obtain ⟨E, hle, hs⟩ := AdelicLocalization.split_larger F T hT D
  exact ⟨E, hs, ⟨i, hle (IntermediateField.mem_adjoin_simple_self F i)⟩, Subtype.ext hi⟩

variable (κ : fixedDual (geometricAction F T))

set_option maxHeartbeats 800000

/-- Pass from embeddings indexed by the disjoint union of places to the finite and
infinite families used to project the adelic transfer. -/
def toPlaceEmbeddings (i : Embeddings F) : PlaceEmbeddings F K :=
  ⟨fun v => i (.inr v), fun w => i (.inl w)⟩

theorem toPlaceEmbeddings_standard :
    toPlaceEmbeddings F (standardEmbeddings F) = PlaceEmbeddings.standard F := rfl

include hT in
/-- With arbitrary place embeddings, the real value can be realized by an adelic
cocycle whose local classes at every other place are trivial. -/
theorem real_comparison_at (i : Embeddings F) (w : NumberField.InfinitePlace F) (hw : w.IsReal)
    (y : LocalTorusH1 F w.Completion T) (d : ℂˣ)
    (hp : PairsAt T i κ (.inl w) (classEquiv F w.Completion T y) d) :
    ∃ b, ∃ hb : IsAdelicCocycle F T b,
      HasAdelicTorusValue F T (reduction F T b hb) κ d ∧
      IsLocalComponent F w.Completion T (adeleInfiniteEvaluation F w) (i (.inl w)) b y ∧
      (∀ v : HeightOneSpectrum (𝓞 F), IsLocalComponent F (v.adicCompletion F) T
        (adeleFiniteEvaluation F v) (i (.inr v)) b 1) ∧
      (∀ w' : NumberField.InfinitePlace F, w' ≠ w → IsLocalComponent F w'.Completion T
        (adeleInfiniteEvaluation F w') (i (.inl w')) b 1) := by
  let emb := toPlaceEmbeddings F i
  obtain ⟨E, hs, r, hr⟩ := split_with_sign F T hT w hw
  have : NumberField E := NumberField.of_module_finite F E
  have hc := isComplex_realPlace_of_sq_eq_neg_one emb E.1 w hr
  let j : K →ₐ[F] AlgebraicClosure w.Completion := i (.inl w)
  let χ := dualAt F T hT (.inl w) j κ
  have hχ (v) : χ.val (ofAdd (chart F w.Completion T j hT v)) = κ.val (ofAdd v) :=
    pushFixed_apply (chart F w.Completion T j hT)
      (restrictDual (geometricAction F T) (decompositionMonoidHom w.Completion j) κ) v
  obtain ⟨_, x, hn, hd, hproj⟩ := lift_sign F T hT w.Completion j E hs κ χ hχ y d
    ((pairsAt_iff F T hT (.inl w) κ i _ d).mp hp)
  obtain ⟨b, hb, hv, hp', hf, hw'⟩ := real_single T emb E.1 w realFundamentalClassStatement
    hw hc x hs hn
  exact ⟨b, hb, hd ▸ hv κ, hproj _ b hp', hf, hw'⟩

include hT in
/-- The real single-place witness for `assemble`, with the standard embeddings. -/
theorem real_comparison (w : {w : NumberField.InfinitePlace F // w.IsReal})
    (y : LocalTorusH1 F w.1.Completion T) (d : ℂˣ)
    (hp : PairsAt T (standardEmbeddings F) κ (.inl w.1) (classEquiv F w.1.Completion T y) d) :
    ∃ b, (1, Pi.mulSingle w y, b) ∈ graph F T ∧ HasAdelicTorusValue F T b κ d := by
  obtain ⟨b, hb, hv, hc, hf, hr⟩ :=
    real_comparison_at F T hT κ (standardEmbeddings F) w.1 w.2 y d hp
  refine ⟨reduction F T b hb, ⟨b, hb, hf, ?_, rfl⟩, hv⟩
  intro w'
  change IsRealComponent F T w' b ((Pi.mulSingle w y : RealFamily F T) w')
  by_cases he : w' = w
  · subst w'
    rw [Pi.mulSingle_eq_same]
    exact hc
  · rw [Pi.mulSingle_eq_of_ne he]
    exact hr w'.1 (fun h => he (Subtype.ext h))

end Langlands.Stabilization.Elliptic.TorusTransfer

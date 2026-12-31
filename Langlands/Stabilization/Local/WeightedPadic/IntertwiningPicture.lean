import Langlands.Stabilization.Local.WeightedPadic.IntertwiningContinuation
import Langlands.TraceFormula.Local.ConstantTerm.RationalDescentProof
import Langlands.Representation.Induction.CompactQuotientProof
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTransport
import Langlands.Analysis.Local.SiegelSetMeasure

/-! # Twisted fixed sections and the common Levi compact picture -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted TwistPolynomial
open Plancherel Aubert.General Induction HaarModulus
open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition
open Plancherel.DynamicCommonLeviCompact Plancherel.DynamicCommonLeviPresentationComparison
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup centralizerClosedImmersion centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option quotPrecheck false
universe v u r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (L : SourceLevi X M) (e : HeightImage M.α ≃+ Λ) (τ : TemperedOmega.{u} M)
  {χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ X.G}
  (s : Realizes χ ψ L.L.incl L.L.levi L.L.radical)
  (hc : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (E₀ : rationalPoints M.G ≃ₜ* levi χ) (hE₀ : ∀ m, (E₀ m).val = L.L.chart.i m)
  (φ : ComplexTwist Λ → unramifiedCharacters (normCharacters χ))
  (hφ : ∀ z m, ((parameterTransport χ (φ z)).val (E₀ m) : ℂ) =
    twistValues z (e ((twistedHeight M.α).height m)))

local notation "G₀" => rationalPoints X.G
local notation "M₀" => rationalPoints M.G
local notation "d" => commonDecomposition χ ψ hc
local notation "hU" => radical_isClosed ψ

private theorem chart_root (U : Subgroup G₀) (h : L.L.chart.U = U) (hU' : IsClosed (U : Set G₀))
    (hM : levi χ ≤ Subgroup.normalizer (U : Set G₀)) (m : M₀) (hi : (E₀ m).val = L.L.chart.i m) :
    (closedHalfCharacter U hU' (levi χ) hM (E₀ m) : ℂ) = inducingFactor L e 0 m := by
  subst U
  let C := L.L.chart
  let : LocallyCompactSpace C.U := C.closed.locallyCompactSpace
  let g : Subgroup.normalizer (C.U : Set G₀) := ⟨(E₀ m).val,hM (E₀ m).property⟩
  have hg : (C.adU 1).trans (normalizerConj C.U g) = C.adU m := by
    apply ContinuousMulEquiv.ext
    intro a
    apply Subtype.ext
    change (normalizerConj C.U g (C.adU 1 a)).val = (C.adU m a).val
    have hj : C.j m = (rationalTwist X.α).left (C.i m) (C.j 1) :=
      (congrArg C.j (mul_one m).symm).trans (C.left m 1)
    rw [normalizerConj_apply,show g.val = C.i m from hi,C.restrict,C.restrict,hj,
      TwistedSpace.ad_left,MulEquiv.trans_apply,MulAut.conj_apply]
  have hr (x : M₀) : mulEquivHaarChar (C.adU x) = C.root x ^ 2 := by
    have he := TraceFormula.Local.ConstantTerm.LeviChart.ofParabolic_modulus C L.measures.iwasawa x
    unfold TraceFormula.Local.ConstantTerm.LeviChart.modulus at he
    rwa [TraceFormula.Local.ConstantTerm.LeviChart.ofParabolic_adU] at he
  have he := hr m
  rw [← hg,mulEquivHaarChar_trans,hr] at he
  have hx := congrArg NNReal.sqrt he
  rw [NNReal.sqrt_mul,NNReal.sqrt_sq,NNReal.sqrt_sq] at hx
  have hx' : NNReal.sqrt (mulEquivHaarChar (normalizerConj C.U g)) = C.root m / C.root 1 :=
    (eq_div_iff (C.positive 1).ne').mpr ((mul_comm _ _).trans hx)
  have heq : (closedHalfCharacter C.U hU' (levi χ) hM (E₀ m) : ℂ) =
      ((NNReal.sqrt (mulEquivHaarChar (normalizerConj C.U g)) : ℝ) : ℂ) := by
    exact congrArg (fun a : ℝ≥0 => ((NNReal.sqrt a : ℝ) : ℂ))
      (SiegelSetMeasure.coe_closedNormalizerCharacter hU' g)
  rw [heq]
  have hp (x : Λ) : phase x 0 = 1 := by rw [← val_unitary,unitary_zero]; rfl
  rw [hx',inducingFactor,hp,mul_one,NNReal.coe_div,Complex.ofReal_div]

abbrev inducing := SmoothRep.pullback E₀.symm τ.π

theorem inducing_good : (inducing τ E₀).IsAdmissible ∧ (inducing τ E₀).HasFiniteLength ∧
    IsUnitarizable (inducing τ E₀).representation := by
  exact ⟨isAdmissible_comp_continuousMulEquiv τ.π.representation E₀.symm τ.admissible,
    SmoothRep.pullbackFunctor_preservesFiniteLength E₀.symm τ.π τ.length,
    IsUnitarizable.comp ⟨τ.unitary.choose⟩ E₀.symm.toMonoidHom⟩

local notation "A" => inducing τ E₀
local notation "B" z => Plancherel.ActualCommonLeviTensor.twistObject χ (φ z) A
local notation "I" z => UnramifiedLeviInduction d hU (leviNormCharacters χ) (parameterTransport χ (φ z)) A

def shifted (z : ComplexTwist Λ) (f : G₀ → τ.π) (x : G₀) : τ.π :=
  twistValues z (parHeight L e x) • f x

private theorem smul_cancel {V : Type u} [AddCommGroup V] [Module ℂ V] (a b : ℂ)
    (ha : a ≠ 0) (x y : V) : a • x = b • a • y ↔ x = b • y := by
  rw [smul_comm b a]
  exact (smul_right_injective V ha).eq_iff

include s hE₀ hφ in
private theorem cov_iff (z : ComplexTwist Λ) (f : G₀ → τ.π) :
    LeviNormalizedCovariant d hU (B z) (shifted L e τ z f) ↔
      ∀ m (a : L.L.chart.U) x,
        f (L.L.chart.i m * a.val * x) = inducingFactor L e 0 m • τ.π.representation m (f x) := by
  have hm (m : M₀) (a : L.L.chart.U) (x : G₀) :
      shifted L e τ z f ((E₀ m).val * a.val * x) =
          (closedHalfCharacter (radical ψ) hU (levi χ) (d).levi_le_normalizer (E₀ m) : ℂ) •
            (B z).representation (E₀ m) (shifted L e τ z f x) ↔
        f (L.L.chart.i m * a.val * x) = inducingFactor L e 0 m • τ.π.representation m (f x) := by
    change _ = _ • (((parameterTransport χ (φ z)).val (E₀ m) : ℂ) •
      τ.π.representation (E₀.symm (E₀ m)) (shifted L e τ z f x)) ↔ _
    rw [chart_root L e E₀ _ (radical_eq s) hU (d).levi_le_normalizer m (hE₀ m),
      hφ z m,ContinuousMulEquiv.symm_apply_apply,hE₀ m]
    unfold shifted
    rw [parHeight_mul,val_add,map_smul,← mul_smul]
    exact smul_cancel _ _ (mul_ne_zero (val_ne z _) (val_ne z _))
      (f _) (τ.π.representation m (f x))
  constructor
  · intro h m a x
    exact (hm m a x).mp (h (E₀ m) ⟨a.val,(radical_eq s) ▸ a.property⟩ x)
  · intro h m a x
    obtain ⟨m,rfl⟩ := E₀.surjective m
    let b : L.L.chart.U := ⟨a.val,(radical_eq s).symm ▸ a.property⟩
    exact (hm m b x).mpr (h m b x)

variable (K : OpenSubgroup (rationalPoints X.G)) (hK : IsCompact (K : Set (rationalPoints X.G)))
  (hψK : ∀ g : (rationalPoints X.G), ∃ p : parabolic ψ, ∃ k : K, g = p.val * k.val)
  (hle : L.L.chart.K ≤ K.toSubgroup)
  {N : OpenSubgroup (rationalPoints X.G)} (flat : FlatLevel L N)
  {H : Type r} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (i : H →ₗ[ℂ] sections L e τ 0) (hi : FixedBlock L e τ N i)

local notation "C₀" => CompactInductionPicture d K A
local notation "cpt" z => compactEquiv χ X.D.reductive K hK ψ hc hψK (φ z) A

def input (z : ComplexTwist Λ) (v : H) : I z :=
  leviNormalizedFunctionOf d hU (B z) (shifted L e τ z (i v).val)
    ((cov_iff L e τ s hc E₀ hE₀ φ hφ z _).mpr (i v).property.2) N (fun k x => by
      unfold shifted
      rw [flat_mul L e flat x k, (hi.2 _).mp ⟨v,rfl⟩ x k])

local notation "inp" => input L e τ s hc E₀ hE₀ φ hφ flat i hi

include hle in
theorem cpt_input (z : ComplexTwist Λ) (v : H) (k : K) :
    eval _ _ ((cpt z) (inp z v)) k = (i v).val k.val := by
  change twistValues z (parHeight L e k.val) • (i v).val k.val = _
  have hk : parHeight L e k.val = 0 := by
    simpa only [map_one, Subgroup.coe_one, one_mul, height_one, map_zero] using
      parHeight_eq_of_le L e hK hle 1 1 k.val k.property
  rw [hk, val_zero, one_smul]

local notation "ev_in" => cpt_input L e τ s hc E₀ hE₀ φ hφ K hK hψK hle flat i hi

private theorem picture_ext {f g : C₀} (h : ∀ k : K, eval _ _ f k = eval _ _ g k) : f = g :=
  Subtype.ext (Subtype.ext (funext h))

/-- Compact restriction of the fixed block, independent of the parameter. -/
def pack : H →ₗ[ℂ] C₀ where
  toFun v := (cpt 1) (inp 1 v)
  map_add' v w := by
    apply picture_ext (hc := hc)
    intro k
    change eval _ _ ((cpt 1) (inp 1 (v+w))) k = eval _ _ ((cpt 1) (inp 1 v)) k +
      eval _ _ ((cpt 1) (inp 1 w)) k
    rw [ev_in,ev_in,ev_in,map_add]
    rfl
  map_smul' a v := by
    apply picture_ext (hc := hc)
    intro k
    change eval _ _ ((cpt 1) (inp 1 (a • v))) k = a • eval _ _ ((cpt 1) (inp 1 v)) k
    rw [ev_in,ev_in,map_smul]
    rfl

local notation "pk" => pack L e τ s hc E₀ hE₀ φ hφ K hK hψK hle flat i hi

theorem cpt_eq (z : ComplexTwist Λ) (v : H) : (cpt z) (inp z v) = pk v := by
  apply picture_ext (hc := hc)
  intro k
  exact (ev_in z v k).trans (ev_in 1 v k).symm

theorem pack_injective : Function.Injective pk := by
  intro v w h
  apply hi.1
  apply extK
  intro k hk
  let b : K := ⟨k,hle hk⟩
  exact (ev_in 1 v b).symm.trans ((congrArg (fun f : C₀ => eval _ _ f b) h).trans (ev_in 1 w b))

theorem input_fixed (z : ComplexTwist Λ) (v : H) (k : N) :
    (I z).representation k.val (inp z v) = inp z v := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change shifted L e τ z (i v).val (x * k.val) = shifted L e τ z (i v).val x
  unfold shifted
  rw [flat_mul L e flat x k, (hi.2 _).mp ⟨v,rfl⟩ x k]

theorem exists_input (z : ComplexTwist Λ) (g : I z)
    (hg : ∀ k : N, (I z).representation k.val g = g) : ∃ v, inp z v = g := by
  let R := leviInflatedInducingRepresentation d hU (B z)
  let f : G₀ → τ.π := fun x => (twistValues z (parHeight L e x))⁻¹ • eval _ R g x
  have hf (x : G₀) (k : N) : f (x * k.val) = f x := by
    have he : eval _ R g (x * k.val) = eval _ R g x :=
      congrArg (fun y : I z => eval _ R y x) (hg k)
    unfold f
    rw [he, flat_mul L e flat]
  have hloc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    refine ⟨(fun k => x * k) '' (N : Set G₀), isOpenMap_mul_left x _ N.isOpen,
      ⟨1,N.one_mem,mul_one x⟩,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact hf x ⟨k,hk⟩
  have hs : shifted L e τ z f = eval _ R g := by
    funext x
    exact smul_inv_smul₀ (val_ne z (parHeight L e x)) (eval _ R g x)
  have hcov : LeviNormalizedCovariant d hU (B z) (shifted L e τ z f) := by
    rw [hs]
    exact (leviInflated_covariant_iff d hU (B z) _).mp (eval_covariant _ R g)
  let f₀ : sections L e τ 0 := ⟨f,hloc,(cov_iff L e τ s hc E₀ hE₀ φ hφ z f).mp hcov⟩
  obtain ⟨v,hv⟩ := (hi.2 f₀).mpr hf
  refine ⟨v,Subtype.ext (Subtype.ext ?_)⟩
  change shifted L e τ z (i v).val = eval _ R g
  rw [hv]
  exact hs

end Langlands.Stabilization.Local.WeightedPadic.StandardChart

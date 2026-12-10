import Langlands.Representation.RealReductive.TwistedWeylExtension
import Langlands.Geometry.Manifold.LinearLieGroup.ConjugationPushforward
import Langlands.BaseChange.RegularOrbitParameters

/-! # The common compact torus and its exponential Lie algebra -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.TwistedWeyl

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open Langlands.LinearLieGroup NormedSpace Set Filter _root_.Topology
open scoped Matrix.Norms.L2Operator Topology

variable {n : ℕ}
local notation "A" => MatrixAlgebra n
local notation "G" => ComplexGroup n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)
local notation "κ" => compactInvolution n
local notation "Reg" => ClozelRealPlace.IsRegular

/-- The compact centralizer of the square of the seed point. -/
def squareTorus (a : G) : Subgroup G := K ⊓ Subgroup.centralizer {a * a}

@[simp] theorem mem_squareTorus {u a : G} :
    u ∈ squareTorus a ↔ u ∈ K ∧ Commute u (a * a) :=
  and_congr_right (fun _ => Subgroup.mem_centralizer_singleton_iff)

theorem self_mem_squareTorus {a : G} (ha : a ∈ K) : a ∈ squareTorus a :=
  mem_squareTorus.mpr ⟨ha, (Commute.refl a).mul_right (Commute.refl a)⟩

theorem squareTorus_commute {a x y : G} (hr : Reg (a * a))
    (hx : x ∈ squareTorus a) (hy : y ∈ squareTorus a) : Commute x y :=
  commute_units_of_regular_commutant hr (mem_squareTorus.mp hx).2 (mem_squareTorus.mp hy).2

theorem compactInverseUnits_eq_self_of_mem_compact {g : G} (hg : g ∈ K) :
    (κ).inverseUnits g = g := by
  rw [compactInverseUnits_apply, star_inv, (mem_compactUnitary_iff_star g).mp hg, inv_inv]

theorem squareTorus_twist_stable (a : G) (u : G) (hu : u ∈ squareTorus a) :
    (κ).inverseUnits u ∈ squareTorus a := by
  rwa [compactInverseUnits_eq_self_of_mem_compact (mem_squareTorus.mp hu).1]

theorem squareTorus_isCompact {a : G} (ha : a ∈ K) (hr : Reg (a * a)) :
    IsCompact (squareTorus a : Set G) := by
  rw [show squareTorus a = twistedCentralizer (κ).inverseUnits a from
    (compactTwistedCentralizer_eq ha hr).symm]
  exact compactTwistedCentralizer_isCompact ha hr

theorem compactTwistedCentralizer_eq_squareTorus {a u : G} (ha : a ∈ K) (hr : Reg (a * a))
    (hu : u ∈ squareTorus a) (hru : Reg (u * u)) :
    twistedCentralizer (κ).inverseUnits u = squareTorus a :=
  (compactTwistedCentralizer_eq_of_regular_commute (mem_squareTorus.mp hu).1 ha hru hr
    (squareTorus_commute hr hu (self_mem_squareTorus ha))).trans (compactTwistedCentralizer_eq ha hr)

/-- The skew-adjoint subspace of the full matrix algebra. -/
abbrev compactLie (n : ℕ) : Submodule ℝ (MatrixAlgebra n) :=
  LinearMap.ker (LinearMap.id + (compactInvolution n).linear)

theorem mem_compactLie (X : A) : X ∈ compactLie n ↔ star X = -X := by
  change X + (compactInvolution n) X = 0 ↔ _
  rw [compactInvolution_apply_eq_star, add_comm, add_eq_zero_iff_eq_neg]

theorem isExpLieAlgebra_compact (n : ℕ) :
    IsExpLieAlgebra (AlgebraInvolution.unitary (compactInvolution n)) (compactLie n) := by
  refine ⟨?_, ?_⟩
  · intro X hX
    apply (mem_compactUnitary_iff_star (expUnit (MatrixAlgebra n) X)).mpr
    apply Units.ext
    change star (exp X) = exp (-X)
    rw [star_exp, (mem_compactLie X).mp hX]
  · let e := expPartialHomeomorph (MatrixAlgebra n)
    have heo := e.open_source
    have he0 := zero_mem_expPartialHomeomorph_source (MatrixAlgebra n)
    refine ⟨e.source ∩ ((star : MatrixAlgebra n → MatrixAlgebra n) ⁻¹' e.source ∩ Neg.neg ⁻¹' e.source),
      heo.inter ((heo.preimage continuous_star).inter (heo.preimage continuous_neg)),
      ⟨he0, by simpa only [mem_inter_iff, mem_preimage, star_zero, neg_zero] using And.intro he0 he0⟩,
      fun _ h => h.1, ?_⟩
    rintro X ⟨_, hXstar, hXneg⟩ h
    have he := congrArg Units.val ((mem_compactUnitary_iff_star _).mp h)
    change star (exp X) = exp (-X) at he
    rw [star_exp] at he
    exact (mem_compactLie X).mpr (e.injOn hXstar hXneg he)

/-- The fixed space of the translated twisted adjoint at the seed point. -/
abbrev squareTorusLie (a : G) := twistedCentralizerLie κ a

theorem isExpLieAlgebra_squareTorus {a : G} (ha : a ∈ K) (hr : Reg (a * a)) :
    IsExpLieAlgebra (squareTorus a) (squareTorusLie a) := by
  let hK := isExpLieAlgebra_compact n
  let e := expPartialHomeomorph A
  let c : A → A := fun X => (a * a).val * X * ((a * a)⁻¹ : G).val
  have chc : Continuous c := (continuous_const.mul continuous_id).mul continuous_const
  have hc0 : c 0 = 0 := by simp [c]
  have hec (X : A) : exp (c X) = c (exp X) := by
    let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
    exact NormedSpace.exp_units_conj (a * a) X
  have hcomm (X : A) : Commute X (a * a).val ↔ c X = X := by
    constructor
    · intro h
      change (a * a).val * X * ((a * a)⁻¹ : G).val = X
      rw [← h.eq, mul_assoc, Units.mul_inv, mul_one]
    · intro h
      have he := congrArg (· * (a * a).val) h
      change ((a * a).val * X * ((a * a)⁻¹ : G).val) * (a * a).val = X * (a * a).val at he
      rw [mul_assoc, Units.inv_mul, mul_one] at he
      exact he.symm
  refine ⟨?_, ?_⟩
  · intro X hX
    obtain ⟨hsk, hc⟩ := (mem_compactTwistedCentralizerLie_iff ha hr X).mp hX
    refine mem_squareTorus.mpr ⟨hK.expUnit_mem _ ((mem_compactLie X).mpr hsk), ?_⟩
    apply Commute.units_of_val
    apply (hcomm (exp X)).mpr
    rw [← hec, (hcomm X).mp hc]
  · refine ⟨hK.nhd ∩ c ⁻¹' e.source, hK.isOpen_nhd.inter (e.open_source.preimage chc),
      ⟨hK.zero_mem_nhd, by rw [mem_preimage, hc0]; exact zero_mem_expPartialHomeomorph_source _⟩,
      fun _ h => hK.nhd_subset h.1, ?_⟩
    rintro X ⟨hX, hXc⟩ hExp
    obtain ⟨hU, hcX⟩ := mem_squareTorus.mp hExp
    apply (mem_compactTwistedCentralizerLie_iff ha hr X).mpr
    refine ⟨(mem_compactLie X).mp (hK.mem_of_mem_nhd hX hU), (hcomm X).mpr ?_⟩
    apply e.injOn hXc (hK.nhd_subset hX)
    change exp (c X) = exp X
    rw [hec]
    exact (hcomm (exp X)).mp hcX.units_val

theorem isOpen_regular (n : ℕ) : IsOpen {g : ComplexGroup n | ClozelRealPlace.IsRegular g} := by
  let e := Units.map (Pi.evalRingHom (fun _ : Unit => Matrix (Fin n) (Fin n) ℂ) ()).toMonoidHom
  have he : Continuous (e : ComplexGroup n → Matrix.GeneralLinearGroup (Fin n) ℂ) := by
    apply Units.continuous_iff.mpr
    refine ⟨continuous_matrixOf, ?_⟩
    exact continuous_matrixOf.comp continuous_inv
  exact (Langlands.BaseChange.isOpen_regularSemisimple (F := ℂ) n).preimage he

section TorusInExtension

variable {n : ℕ} (P : Subgroup (ComplexGroup n))
  (hP : ∀ (g : ComplexGroup n), g ∈ P → (compactInvolution n).inverseUnits g ∈ P)

/-- The extension of the compact torus, viewed as a subgroup of the ambient extension. -/
def torusInExtension (a : ComplexGroup n) : Subgroup (liftToExtension P hP) :=
  (liftToExtension (squareTorus a) (squareTorus_twist_stable a)).comap (liftToExtension P hP).subtype

theorem torusInExtension_isClosed {a : ComplexGroup n}
    (ha : a ∈ (compactInvolution n).unitary) (hr : ClozelRealPlace.IsRegular (a * a)) :
    IsClosed (torusInExtension P hP a : Set (liftToExtension P hP)) :=
  (isClosed_liftToExtension (hP := squareTorus_twist_stable a)
    (squareTorus_isCompact ha hr).isClosed).preimage continuous_subtype_val

theorem torusInExtension_isCompact {a : ComplexGroup n}
    (ha : a ∈ (compactInvolution n).unitary) (hr : ClozelRealPlace.IsRegular (a * a))
    (hTP : squareTorus a ≤ P) :
    IsCompact (torusInExtension P hP a : Set (liftToExtension P hP)) := by
  have hT := squareTorus_isCompact ha hr
  rw [IsEmbedding.subtypeVal.isInducing.isCompact_iff]
  convert (hT.image (continuous_evenUnit n)).union (hT.image (isClosedEmbedding_oddUnit n).continuous) using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    have hzP : z ∈ liftToExtension P hP := by
      rcases hz with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
      · exact evenUnit_mem (hTP hg)
      · exact oddUnit_mem (hTP hg)
    exact ⟨⟨z, hzP⟩, hz, rfl⟩

/-- Even torus coordinates in the extended ambient group. -/
def evenT {a : ComplexGroup n} (hTP : squareTorus a ≤ P) :
    squareTorus a →* torusInExtension P hP a where
  toFun t := ⟨evenIn P hP ⟨t.val, hTP t.2⟩, evenUnit_mem (hP := squareTorus_twist_stable a) t.2⟩
  map_one' := by apply Subtype.ext; apply Subtype.ext; exact map_one (evenUnit n)
  map_mul' _ _ := by apply Subtype.ext; apply Subtype.ext; exact map_mul (evenUnit n) _ _

/-- Odd torus coordinates in the extended ambient group. -/
def oddT {a : ComplexGroup n} (hTP : squareTorus a ≤ P) (t : squareTorus a) : torusInExtension P hP a :=
  ⟨oddIn P hP ⟨t.val, hTP t.2⟩, oddUnit_mem (hP := squareTorus_twist_stable a) t.2⟩

theorem oddT_val {a : ComplexGroup n} (hTP : squareTorus a ≤ P) (t : squareTorus a) :
    (oddT P hP hTP t).val = oddIn P hP ⟨t.val, hTP t.2⟩ := rfl

theorem evenT_or_oddT {a : ComplexGroup n} (hTP : squareTorus a ≤ P) (x : torusInExtension P hP a) :
    (∃ t : squareTorus a, evenT P hP hTP t = x) ∨ ∃ t : squareTorus a, oddT P hP hTP t = x := by
  have he : x.val.val ∈ liftToExtension (squareTorus a) (squareTorus_twist_stable a) := x.2
  rcases he with ⟨g, hg, he⟩ | ⟨g, hg, he⟩
  · exact Or.inl ⟨⟨g, hg⟩, Subtype.ext (Subtype.ext he)⟩
  · exact Or.inr ⟨⟨g, hg⟩, Subtype.ext (Subtype.ext he)⟩

theorem torusInExtension_mul_comm {a : ComplexGroup n} (hr : ClozelRealPlace.IsRegular (a * a))
    {x y : liftToExtension P hP} (hx : x ∈ torusInExtension P hP a)
    (hy : y ∈ torusInExtension P hP a) : x * y = y * x := by
  apply Subtype.ext
  have hx' : x.val ∈ liftToExtension (squareTorus a) (squareTorus_twist_stable a) := hx
  have hy' : y.val ∈ liftToExtension (squareTorus a) (squareTorus_twist_stable a) := hy
  change x.val * y.val = y.val * x.val
  rcases hx' with ⟨g, hg, he⟩ | ⟨g, hg, he⟩ <;>
    rcases hy' with ⟨k, hk, hk'⟩ | ⟨k, hk, hk'⟩ <;> rw [← he, ← hk']
  · rw [← map_mul, ← map_mul, (squareTorus_commute hr hg hk).eq]
  · rw [evenUnit_mul_oddUnit, oddUnit_mul_evenUnit,
      compactInverseUnits_eq_self_of_mem_compact (mem_squareTorus.mp hg).1,
      (squareTorus_commute hr hg hk).eq]
  · rw [oddUnit_mul_evenUnit, evenUnit_mul_oddUnit,
      compactInverseUnits_eq_self_of_mem_compact (mem_squareTorus.mp hk).1,
      (squareTorus_commute hr hg hk).eq]
  · rw [oddUnit_mul_oddUnit, oddUnit_mul_oddUnit,
      compactInverseUnits_eq_self_of_mem_compact (mem_squareTorus.mp hg).1,
      compactInverseUnits_eq_self_of_mem_compact (mem_squareTorus.mp hk).1,
      (squareTorus_commute hr hg hk).eq]

set_option maxHeartbeats 800000 in
theorem centralizer_oddT_eq {a : ComplexGroup n} (ha : a ∈ (compactInvolution n).unitary)
    (hr : ClozelRealPlace.IsRegular (a * a)) (hTP : squareTorus a ≤ P) (t : squareTorus a)
    (ht : ClozelRealPlace.IsRegular (t.val * t.val)) :
    Subgroup.centralizer {(oddT P hP hTP t).val} = torusInExtension P hP a := by
  let u := (oddT P hP hTP t).val
  let s := oddIn P hP 1
  have hs : s ∈ torusInExtension P hP a := by
    change (oddUnit n (1 : ComplexGroup n)) ∈
      liftToExtension (squareTorus a) (squareTorus_twist_stable a)
    exact oddUnit_mem (squareTorus a).one_mem
  have hsu : Commute s u := torusInExtension_mul_comm P hP hr hs (oddT P hP hTP t).2
  have hEven (x : P) (hx : Commute (evenIn P hP x) u) : (x : ComplexGroup n) ∈ squareTorus a := by
    rw [← compactTwistedCentralizer_eq_squareTorus ha hr t.2 ht]
    have he : (evenIn P hP x)⁻¹ * u * evenIn P hP x = u := by
      rw [mul_assoc, ← hx.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [show u = oddIn P hP ⟨t.val, hTP t.2⟩ from rfl, evenIn_conj_oddIn] at he
    exact congrArg Subtype.val (oddIn_injective P hP he)
  ext x
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro hx
    rcases even_or_odd P hP x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact evenUnit_mem (hP := squareTorus_twist_stable a) (hEven y hx)
    · have he : Commute (evenIn P hP y) u := by
        have hk : oddIn P hP y * u = u * oddIn P hP y := hx
        rw [oddIn_eq_mul, mul_assoc (evenIn P hP y) s, hsu.eq, ← mul_assoc,
          ← mul_assoc u (evenIn P hP y) s] at hk
        exact mul_right_cancel hk
      exact oddUnit_mem (hP := squareTorus_twist_stable a) (hEven y he)
  · intro hx
    exact torusInExtension_mul_comm P hP hr hx (oddT P hP hTP t).2

/-- The subspace of the extended Lie algebra obtained from the compact torus Lie algebra. -/
def torusLieInExtension (a : ComplexGroup n) (W : Submodule ℝ (MatrixAlgebra n)) :
    Submodule ℝ (W.map (graphLieMap n)) :=
  ((squareTorusLie a).map (graphLieMap n)).comap (W.map (graphLieMap n)).subtype

theorem mem_torusLieInExtension_iff {a : ComplexGroup n} {W : Submodule ℝ (MatrixAlgebra n)}
    (X : W.map (graphLieMap n)) : X ∈ torusLieInExtension a W ↔
      ((graphLieEquivOn W).symm X : MatrixAlgebra n) ∈ squareTorusLie a := by
  have hX : graphLieMap n ((graphLieEquivOn W).symm X : MatrixAlgebra n) = (X : ExtensionAlgebra n) :=
    congrArg Subtype.val ((graphLieEquivOn W).apply_symm_apply X)
  change ((X : ExtensionAlgebra n) ∈ (squareTorusLie a).map (graphLieMap n)) ↔ _
  constructor
  · rintro ⟨Y, hY, he⟩
    rwa [← graphLieMap_injective n (he.trans hX.symm)]
  · exact fun he => ⟨_, he, hX⟩

set_option maxHeartbeats 1000000 in
theorem isAbelianLieSubgroup_torusInExtension {a : ComplexGroup n}
    (ha : a ∈ (compactInvolution n).unitary) (hr : ClozelRealPlace.IsRegular (a * a))
    (hTP : squareTorus a ≤ P) {W : Submodule ℝ (MatrixAlgebra n)} (hWT : squareTorusLie a ≤ W)
    (h : IsExpLieAlgebra (liftToExtension P hP) (W.map (graphLieMap n))) :
    h.IsAbelianLieSubgroup (torusInExtension P hP a) (torusLieInExtension a W) := by
  let hT := isExpLieAlgebra_liftToExtension (hP := squareTorus_twist_stable a)
    (isExpLieAlgebra_squareTorus ha hr)
  refine ⟨?_, ?_, fun _ hx _ hy => torusInExtension_mul_comm P hP hr hx hy, ?_, ?_⟩
  · intro Y hY
    exact hT.expUnit_mem _ hY
  · intro ε hε
    let Z := liftToExtension P hP
    let e := expPartialHomeomorph (ExtensionAlgebra n)
    let val₂ : Z → ExtensionAlgebra n := fun x => x.val.val
    let log : Z → ExtensionAlgebra n := e.symm ∘ val₂
    have hv : Continuous val₂ := Units.continuous_val.comp continuous_subtype_val
    have hvOne : val₂ (1 : Z) ∈ e.target := one_mem_expPartialHomeomorph_target _
    have hlog : ContinuousAt log (1 : Z) := (e.continuousAt_symm hvOne).comp hv.continuousAt
    have hlog0 : log (1 : Z) = 0 := expPartialHomeomorph_symm_one _
    let N := val₂ ⁻¹' hT.nhdOne ∩ log ⁻¹' Metric.ball 0 ε
    have hN : N ∈ 𝓝 (1 : Z) := by
      exact inter_mem (hv.continuousAt.preimage_mem_nhds (hT.isOpen_nhdOne.mem_nhds hT.one_mem_nhdOne))
        (hlog.preimage_mem_nhds (by rw [hlog0]; exact Metric.ball_mem_nhds _ hε))
    refine ⟨N, hN, ?_⟩
    intro x hx hxN
    have hXval : expUnit (ExtensionAlgebra n) (log x) = x.val := Units.ext (hT.exp_symm hxN.1)
    have hXT : log x ∈ (squareTorusLie a).map (graphLieMap n) :=
      hT.mem_of_mem_nhd (hT.symm_mem_nhd hxN.1) (hXval.symm ▸ hx)
    let Y : W.map (graphLieMap n) := ⟨log x, Submodule.map_mono hWT hXT⟩
    refine ⟨Y, hXT, ?_, (Subtype.ext hXval).symm⟩
    change ‖log x‖ < ε
    simpa only [Metric.mem_ball, dist_zero_right, mem_preimage] using hxN.2
  · intro y hy z hz
    change (y : ExtensionAlgebra n) ∈ (squareTorusLie a).map (graphLieMap n) at hy
    change (z : ExtensionAlgebra n) ∈ (squareTorusLie a).map (graphLieMap n) at hz
    obtain ⟨X, hXT, hX⟩ := hy
    obtain ⟨Y, hYT, hY⟩ := hz
    obtain ⟨hXs, hXc⟩ := (mem_compactTwistedCentralizerLie_iff ha hr X).mp hXT
    obtain ⟨hYs, hYc⟩ := (mem_compactTwistedCentralizerLie_iff ha hr Y).mp hYT
    have hXY := congrFun (commute_of_regular_commutant hr hXc hYc).eq ()
    rw [← hX, ← hY]
    show graphLieMap n X * graphLieMap n Y = graphLieMap n Y * graphLieMap n X
    apply Prod.ext
    · have hs := congrFun hXs ()
      have ht := congrFun hYs ()
      change star (X ()) = -(X ()) at hs
      change star (Y ()) = -(Y ()) at ht
      change Matrix.fromBlocks (X ()) 0 0 (- star (X ())) * Matrix.fromBlocks (Y ()) 0 0 (- star (Y ())) =
        Matrix.fromBlocks (Y ()) 0 0 (- star (Y ())) * Matrix.fromBlocks (X ()) 0 0 (- star (X ()))
      simp only [hs, ht, neg_neg, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        zero_add, add_zero, show X () * Y () = Y () * X () from hXY]
    · rfl
  · intro x hx Y hY
    let X : MatrixAlgebra n := (graphLieEquivOn W).symm Y
    have hXT : X ∈ squareTorusLie a := (mem_torusLieInExtension_iff Y).mp hY
    obtain ⟨hXs, hXc⟩ := (mem_compactTwistedCentralizerLie_iff ha hr X).mp hXT
    apply (graphLieEquivOn W).symm.injective
    apply Subtype.ext
    rcases evenT_or_oddT P hP hTP ⟨x, hx⟩ with ⟨t, ht⟩ | ⟨t, ht⟩
    · have ht' : evenIn P hP ⟨t.val, hTP t.2⟩ = x := congrArg Subtype.val ht
      rw [← ht', adjoint_evenIn_apply h]
      have hXt := commute_of_regular_commutant hr hXc (mem_squareTorus.mp t.2).2.units_val
      change t.val.val * X * (t.val⁻¹ : ComplexGroup n).val = X
      rw [← hXt.eq, mul_assoc, Units.mul_inv, mul_one]
    · have ht' : oddIn P hP ⟨t.val, hTP t.2⟩ = x := congrArg Subtype.val ht
      rw [← ht', adjoint_oddIn_apply h, compactTwistLinear_apply]
      have hXt := commute_of_regular_commutant hr hXc (mem_squareTorus.mp t.2).2.units_val
      change -(t.val.val * star X * (t.val⁻¹ : ComplexGroup n).val) = X
      rw [hXs, mul_neg, neg_mul, neg_neg, ← hXt.eq, mul_assoc, Units.mul_inv, mul_one]

end TorusInExtension

end Langlands.RealReductive.TwistedWeyl

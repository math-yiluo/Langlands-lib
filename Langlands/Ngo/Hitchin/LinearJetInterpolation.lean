import Langlands.Ngo.Hitchin.JetInterpolation
import Langlands.Ngo.Hitchin.Curve
import Langlands.AlgebraicGeometry.Picard.TensorRankOneProof
import Langlands.AlgebraicGeometry.CurveTruncatedDiscProof
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Simultaneous jets in a linear coefficient family -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.CurveTruncatedDisc
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.Ngo.Hitchin
namespace JetLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k K : Type u} [Field k] [Field K] {X : Over (Spec (CommRingCat.of k))}
  {t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)}
  {C : Over X.left} {J : Type u} {N n : ℕ}

/-- Inclusion of the length `N` neighbourhood in the formal disc. -/
abbrev inc (K : Type u) [Field K] (N : ℕ) :
    truncatedDisc K N ⟶ Spec (CommRingCat.of (PowerSeries K)) :=
  Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries K) ^ N})))

/-- Every point of a truncated disc maps to the origin. This also works for the empty
length-zero disc. -/
lemma inc_image (x : truncatedDisc K N) :
    inc K N x = Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := K)))
      (IsLocalRing.closedPoint K) := by
  let p : PrimeSpectrum (PowerSeries K) := inc K N x
  have hp : (PowerSeries.X : PowerSeries K) ∈ p.asIdeal := by
    apply p.isPrime.mem_of_pow_mem N
    change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries K) ^ N})
      (PowerSeries.X ^ N) ∈ (x : PrimeSpectrum _).asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))]
    exact Ideal.zero_mem _
  apply PrimeSpectrum.ext
  change p.asIdeal = Ideal.comap PowerSeries.constantCoeff (IsLocalRing.maximalIdeal K)
  rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot,
    PowerSeries.ker_coeff_eq_max_ideal]
  symm
  apply Ideal.IsMaximal.eq_of_le (by infer_instance) p.isPrime.ne_top
  rw [← PowerSeries.ker_coeff_eq_max_ideal]
  intro f hf
  exact Ideal.mem_of_dvd _ (PowerSeries.X_dvd_iff.mpr hf) hp

/-- Switch the two factors to use the curve restriction theorem over `K`. -/
abbrev cut (δ : FormalDisc X t) (N : ℕ) : truncatedDisc K N ⟶ pullback X.hom t :=
  (inc K N ≫ δ.map) ≫ (pullbackSymmetry t X.hom).hom

lemma cut_over (δ : FormalDisc X t) : cut δ N ≫ pullback.snd X.hom t = truncatedDiscHom K N := by
  rw [cut, Category.assoc, pullbackSymmetry_hom_comp_snd, Category.assoc]
  change inc K N ≫ δ.map ≫ projection X (Over.mk t) = _
  rw [δ.over, truncatedDiscHom, CommRingCat.ofHom_comp, Spec.map_comp]

lemma cut_closed (δ : FormalDisc X t) : IsClosedImmersion (cut δ N) := by
  have : IsClosedImmersion (inc K N ≫ δ.map) := δ.isClosedImmersion N
  unfold cut
  infer_instance

abbrev centre (δ : FormalDisc X t) : Spec (CommRingCat.of K) ⟶ pullback X.hom t :=
  Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := K))) ≫ δ.map ≫
    (pullbackSymmetry t X.hom).hom

lemma centre_over (δ : FormalDisc X t) : centre δ ≫ pullback.snd X.hom t = 𝟙 _ := by
  rw [centre, Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_snd]
  change _ ≫ δ.map ≫ projection X (Over.mk t) = _
  rw [δ.over, ← Spec.map_comp]
  have h : CommRingCat.ofHom (PowerSeries.C (R := K)) ≫
      CommRingCat.ofHom (PowerSeries.constantCoeff (R := K)) = 𝟙 _ := by ext; simp
  rw [h, Spec.map_id]

lemma centre_toCurve (δ : FormalDisc X t) : centre δ ≫ pullback.fst X.hom t = δ.point := by
  rw [centre, Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_fst]
  rfl

lemma cut_image (δ : FormalDisc X t) (x : truncatedDisc K N) :
    cut δ N x = centre δ (IsLocalRing.closedPoint K) := by
  change (pullbackSymmetry t X.hom).hom (δ.map (inc K N x)) = _
  rw [inc_image]
  rfl

lemma cut_disjoint [IsProper X.hom] [IsAlgClosed K] (δ : Fin n → FormalDisc X t)
    (hδ : Function.Injective (fun i => (δ i).point)) (N : ℕ) :
    Pairwise (fun i j => Disjoint (Set.range (cut (δ i) N).base) (Set.range (cut (δ j) N).base)) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have he : centre (δ j) = centre (δ i) := by
    apply ext_of_apply_closedPoint_eq (pullback.snd X.hom t) (centre_over _) (centre_over _)
    exact (cut_image (δ j) y).symm.trans (hy.trans (cut_image (δ i) x))
  apply hij.symm
  apply hδ
  exact (centre_toCurve _).symm.trans ((congrArg (· ≫ pullback.fst X.hom t) he).trans
    (centre_toCurve _))

lemma series_map_id : Spec.map (CommRingCat.ofHom (PowerSeries.map (RingHom.id K))) =
    𝟙 _ := by
  have e : PowerSeries.map (RingHom.id K) = RingHom.id _ :=
    RingHom.ext fun a => congrFun PowerSeries.map_id a
  rw [e, CommRingCat.ofHom_id, Spec.map_id]

lemma extend_id (δ : FormalDisc X t) : δ.extend (RingHom.id K) spec_id_comp = δ.map := by
  apply pullback.hom_ext
  · rw [FormalDisc.extend, pullback.lift_fst]
    exact δ.over.symm
  · rw [FormalDisc.extend, pullback.lift_snd, series_map_id, Category.id_comp]
    rfl

/-- Equality after restriction to the truncated disc means equality of all coefficients
below the given length. -/
lemma coeff_eq_of_inc_comp_eq {a b : Spec (CommRingCat.of (PowerSeries K)) ⟶
      Spec (CommRingCat.of (MvPolynomial J (PowerSeries K)))}
    (h : inc K N ≫ a = inc K N ≫ b) (j : J) (m : Fin N) :
    PowerSeries.coeff (m : ℕ) ((Spec.preimage a).hom (MvPolynomial.X j)) =
    PowerSeries.coeff (m : ℕ) ((Spec.preimage b).hom (MvPolynomial.X j)) := by
  let q := Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries K) ^ N})
  have e : Spec.preimage a ≫ CommRingCat.ofHom q = Spec.preimage b ≫ CommRingCat.ofHom q := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact h
  have he : q ((Spec.preimage a).hom (MvPolynomial.X j)) =
      q ((Spec.preimage b).hom (MvPolynomial.X j)) :=
    congrArg (fun f => CommRingCat.Hom.hom f (MvPolynomial.X j)) e
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  have hc := PowerSeries.X_pow_dvd_iff.mp hd m m.isLt
  rwa [map_sub, sub_eq_zero] at hc

/-- Lift prescribed coefficients to coordinates on the entire disc. -/
def coordinates (w : J → Fin N → K) : J → PowerSeries K := fun j =>
  PowerSeries.mk (fun m => if h : m < N then w j ⟨m, h⟩ else 0)

def evalPoint (w : J → Fin N → K) : Spec (CommRingCat.of (PowerSeries K)) ⟶
    Spec (CommRingCat.of (MvPolynomial J (PowerSeries K))) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id _) (coordinates w)))

lemma evalPoint_over (w : J → Fin N → K) : evalPoint w ≫
    Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := J) (R := PowerSeries K))) = 𝟙 _ := by
  rw [evalPoint, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a : 2
  exact MvPolynomial.eval₂Hom_C (RingHom.id (PowerSeries K)) (coordinates w) a

variable {δ : FormalDisc X t} (τ : DiscTrivialization C δ J)

/-- Use the inverse trivialization, without requiring linearity. -/
def arc (w : J → Fin N → K) : Spec (CommRingCat.of (PowerSeries K)) ⟶
    pullback C.hom δ.toCurve := evalPoint w ≫ τ.iso.inv

lemma arc_snd (w : J → Fin N → K) : arc τ w ≫ pullback.snd C.hom δ.toCurve = 𝟙 _ := by
  rw [arc, ← τ.over, Category.assoc, Iso.inv_hom_id_assoc, evalPoint_over]

lemma arc_fst (w : J → Fin N → K) :
    (arc τ w ≫ pullback.fst C.hom δ.toCurve) ≫ C.hom = δ.toCurve := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, arc_snd, Category.id_comp]

/-- It suffices to match the map to `C` on the truncated disc. -/
lemma localArc_coeff (w : J → Fin N → K) (s : Parameter X C (Over.mk t))
    (h : inc K N ≫ δ.map ≫ s.left = inc K N ≫ arc τ w ≫ pullback.fst C.hom δ.toCurve)
    (j : J) (m : Fin N) : PowerSeries.coeff (m : ℕ)
      (localArc (RingHom.id K) δ spec_id_comp τ s j) = w j m := by
  let a := pullback.lift (δ.extend (RingHom.id K) spec_id_comp ≫ s.left)
    (Spec.map (CommRingCat.ofHom (PowerSeries.map (RingHom.id K))))
    (δ.extend_parameter (RingHom.id K) spec_id_comp s)
  have ha : inc K N ≫ a = inc K N ≫ arc τ w := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, show a ≫ pullback.fst _ _ = _ from
        pullback.lift_fst _ _ _, extend_id]
      exact h
    · rw [Category.assoc, Category.assoc, show a ≫ pullback.snd _ _ = _ from
        pullback.lift_snd _ _ _, series_map_id, arc_snd]
  have he : inc K N ≫ a ≫ τ.iso.hom = inc K N ≫ evalPoint w := by
    rw [← Category.assoc, ha, Category.assoc, arc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  refine (coeff_eq_of_inc_comp_eq he j m).trans ?_
  rw [evalPoint, Spec.preimage_map]
  change PowerSeries.coeff (m : ℕ)
    ((MvPolynomial.eval₂Hom (RingHom.id _) (coordinates w)) (MvPolynomial.X j)) = _
  rw [MvPolynomial.eval₂Hom_X', coordinates, PowerSeries.coeff_mk, dite_eq_left m.isLt]

section Sections

variable {Y : Scheme.{u}} {T : Over Y} {Z : Fin n → Over Y}

/-- Simultaneous surjectivity of restriction to a family of test schemes. -/
def Lifts {S : Scheme.{u}} {W : Fin n → Scheme.{u}} (f : ∀ i, W i ⟶ S) (M : S.Modules) : Prop :=
  ∀ m : ∀ i, Γ((Scheme.Modules.pullback (f i)).obj M, ⊤),
    ∃ s : Γ(M, ⊤), ∀ i, sectionPullbackLE (f i) M (U := ⊤) (V := ⊤)
      (fun _ _ => by simp) s = m i

lemma Lifts.of_iso {S : Scheme.{u}} {W : Fin n → Scheme.{u}} {f : ∀ i, W i ⟶ S}
    {M M' : S.Modules} (h : Lifts f M) (e : M ≅ M') : Lifts f M' := by
  intro m
  choose v hv using fun i =>
    (ConcreteCategory.bijective_of_isIso (((Scheme.Modules.pullback (f i)).map e.hom).app ⊤)).2 (m i)
  obtain ⟨s, hs⟩ := h v
  refine ⟨e.hom.app ⊤ s, fun i => ?_⟩
  rw [← pullback_map_app_sectionPullbackLE, hs, hv]

lemma liftPulled (E : Y.Modules) (g : ∀ i, Z i ⟶ T)
    (h : Lifts (W := fun i => (Z i).left) (fun i => (g i).left)
      ((Scheme.Modules.pullback T.hom).obj E)) (v : ∀ i, PulledSection E (Z i)) :
    ∃ s : PulledSection E T, ∀ i, PulledSection.map E (g i) s = v i := by
  let e := fun i => ((Scheme.Modules.pullbackComp (g i).left T.hom) ≪≫
      Scheme.Modules.pullbackCongr (Over.w (g i))).app E
  choose u hu using fun i => (ConcreteCategory.bijective_of_isIso ((e i).hom.app ⊤)).2 (v i)
  obtain ⟨s, hs⟩ := h u
  refine ⟨s, fun i => ?_⟩
  unfold PulledSection.map
  rw [hs]
  exact hu i

lemma liftPoints {ι : Type u} {E : ι → Y.Modules} {B : Over Y} (l : LinearStructure B E)
    (g : ∀ i, Z i ⟶ T) (h : ∀ a, Lifts (W := fun i => (Z i).left) (fun i => (g i).left)
      ((Scheme.Modules.pullback T.hom).obj (E a))) (v : ∀ i, Z i ⟶ B) :
    ∃ s : T ⟶ B, ∀ i, g i ≫ s = v i := by
  choose u hu using fun a => liftPulled (E a) g (h a) (fun i => l.equiv _ (v i) a)
  refine ⟨(l.equiv T).symm u, fun i => (l.equiv _).injective ?_⟩
  funext a
  rw [l.natural, Equiv.apply_symm_apply, hu]

/-- Pullback of the explicitly sheafified tensor, expressed in the monoidal tensor
used for degree and for restriction on the curve. -/
def tensorComparison {S : Scheme.{u}} (f : S ⟶ Y) (M L : Y.Modules) :
    ((Scheme.Modules.pullback f).obj M ⊗ₘ (Scheme.Modules.pullback f).obj L) ≅
      (Scheme.Modules.pullback f).obj (tensorObj M L) := by
  have := pullbackTensorComparisonIsIso f
  exact SheafOfModules.tensorObjIsoSheafification (R := S.sheaf)
    ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj L) ≪≫
      ((asIso (pullbackTensorComparison f)).app (M, L)).symm

end Sections

lemma power_degree [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (D : LineBundle X.left) (a : ℕ) :
    letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
    Scheme.Modules.degree k (tensorPow D.obj a) = (a : ℤ) * Curve.degree X D := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsProper (X.left ↘ Spec (.of k)) := ‹IsProper X.hom›
  have : SmoothOfRelativeDimension 1 (X.left ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 X.hom›
  have := Curve.invertible X D
  induction a with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact Scheme.Modules.degree_unit k
  | succ a ih =>
    have : Scheme.Modules.IsInvertible (tensorPow D.obj a) :=
      Curve.invertible X ⟨_, tensorPow_isLocallyFreeRankOne X.left D a⟩
    let e : D.obj ⊗ₘ tensorPow D.obj a ≅ tensorObj D.obj (tensorPow D.obj a) :=
      SheafOfModules.tensorObjIsoSheafification (R := X.left.sheaf) _ _
    rw [tensorPow, Scheme.Modules.degree_congr k e.symm, Scheme.Modules.degree_tensorObj,
      ih, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- A coefficient bundle with a fixed positive weight admits a uniform bound for
restriction to any collection of disjoint truncated discs. -/
lemma coefficient_bound (h : UniformRestrictionStatement.{u})
    [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
    (F : X.left.Modules) (r a : ℕ) (hF : IsLocallyFreeOfRank F r) (ha : 0 < a) :
    ∃ d : ℤ, ∀ D : LineBundle X.left, 0 ≤ Curve.degree X D →
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ Spec (.of k))
      (n N : ℕ), d + ↑(n * N) ≤ Curve.degree X D →
      ∀ δ : Fin n → FormalDisc X t, Function.Injective (fun i => (δ i).point) →
        Lifts (W := fun _ => truncatedDisc K N) (fun i => cut (δ i) N)
          ((Scheme.Modules.pullback (pullback.fst X.hom t)).obj (tensorObj F (tensorPow D.obj a))) := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsProper (X.left ↘ Spec (.of k)) := ‹IsProper X.hom›
  have : SmoothOfRelativeDimension 1 (X.left ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 X.hom›
  have : GeometricallyConnected (X.left ↘ Spec (.of k)) := ‹GeometricallyConnected X.hom›
  obtain ⟨d, hd⟩ := h k X.left F r hF
  refine ⟨d, ?_⟩
  intro D hD K _ _ t
  obtain ⟨φ, rfl⟩ : ∃ φ : k →+* K, Spec.map (CommRingCat.ofHom φ) = t :=
    ⟨(Spec.preimage t).hom, Spec.map_preimage t⟩
  let : Algebra k K := φ.toAlgebra
  intro n N hdeg δ hδ
  let P : LineBundle X.left := ⟨tensorPow D.obj a, tensorPow_isLocallyFreeRankOne X.left D a⟩
  have hP : d + ↑(n * N) ≤ Curve.degree (Curve.extend X K) (Curve.extendBundle X P K) := by
    rw [Curve.degree_extend]
    exact hdeg.trans ((le_mul_of_one_le_left hD (show (1 : ℤ) ≤ a by omega)).trans_eq
      (power_degree D a).symm)
  apply Lifts.of_iso _ (tensorComparison (pullback.fst X.hom (Spec.map (CommRingCat.ofHom φ)))
    F (tensorPow D.obj a))
  exact hd K (Curve.extendBundle X P K).obj (Curve.invertible _ _) n N hP
    (fun i => cut (δ i) N) (fun i => cut_closed _) (fun i => cut_over _) (cut_disjoint δ hδ N)

/-- The points specified on the truncated discs assemble into a parameter by the
naturality of the linear structure. -/
lemma interpolate {ι : Type u} {E : ι → X.left.Modules} (l : LinearStructure C E)
    (δ : Fin n → FormalDisc X t) (τ : ∀ i, DiscTrivialization C (δ i) J)
    (w : Fin n × (J × Fin N) → K)
    (h : ∀ a, Lifts (W := fun _ => truncatedDisc K N) (fun i => cut (δ i) N)
      ((Scheme.Modules.pullback (pullback.fst X.hom t)).obj (E a))) :
    ∃ s : Parameter X C (Over.mk t), jetTuple (N := N) (RingHom.id K) spec_id_comp δ τ s = w := by
  let T : Over X.left := Over.mk (pullback.fst X.hom t)
  let Z := fun i => Over.mk (inc K N ≫ (δ i).toCurve)
  let g : ∀ i, Z i ⟶ T := fun i => Over.homMk (cut (δ i) N) (by
    change cut (δ i) N ≫ pullback.fst X.hom t = _
    rw [cut, Category.assoc, pullbackSymmetry_hom_comp_fst, Category.assoc]
    rfl)
  let v := fun i j m => w (i, j, m)
  let p : ∀ i, Z i ⟶ C := fun i => Over.homMk
    (inc K N ≫ arc (τ i) (v i) ≫ pullback.fst C.hom (δ i).toCurve) (by
      rw [Category.assoc, arc_fst]
      rfl)
  obtain ⟨s, hs⟩ := liftPoints l g h p
  let b : family X (Over.mk t) ⟶ T := Over.homMk (pullbackSymmetry t X.hom).hom
    (pullbackSymmetry_hom_comp_fst _ _)
  refine ⟨b ≫ s, ?_⟩
  funext ⟨i, j, m⟩
  apply localArc_coeff (τ i) (v i) _ _ j m
  change inc K N ≫ (δ i).map ≫ (pullbackSymmetry t X.hom).hom ≫ s.left = _
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun f : Z i ⟶ C => f.left) (hs i)

end JetLifting

open JetLifting

/-- Uniform restriction for fixed vector bundles gives uniform interpolation for
the full family of positive twists. -/
theorem linearJetInterpolation_of_uniformRestriction (h : UniformRestrictionStatement.{u}) :
    LinearJetInterpolationStatement.{u} := by
  intro k _ X _ _ _ c hc r L
  obtain ⟨ι, hι, F, ρ, e, hF, he, hl⟩ := hc
  choose d hd using fun a => coefficient_bound (X := X) h (F a) (ρ a) (e a) (hF a) (he a)
  obtain ⟨b, hb⟩ := (Set.finite_range d).bddAbove
  refine ⟨max 0 (b + ↑(r * L)), ?_⟩
  intro D hD K _ _ t n hn δ hδ N hN J τ w
  obtain ⟨l⟩ := hl D
  apply interpolate l δ τ w
  intro a
  apply hd a D ((le_max_left _ _).trans hD) K t n N _ δ hδ
  exact (add_le_add (hb (Set.mem_range_self a))
    (Int.ofNat_le.mpr (Nat.mul_le_mul hn hN))).trans ((le_max_right _ _).trans hD)

/-- Simultaneous interpolation at distinct centres for linear coefficient families. -/
theorem linearJetInterpolation : LinearJetInterpolationStatement.{u} :=
  linearJetInterpolation_of_uniformRestriction uniformRestriction

end Langlands.Ngo.Hitchin

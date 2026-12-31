import Langlands.Stabilization.Local.WeightedPadic.StandardOperatorLaws
import Langlands.LinearAlgebra.GMFamilyWallWeights

/-! # Transport of the forward and return ratios across an adjacent wall -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily WeightedReal
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r

namespace Transport

section Algebra

variable {H K W : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {I : Type*} {S : Set I} {s t p : I}

private theorem bij {f : H →L[ℂ] K} (h : f.IsInvertible) : Function.Bijective f := by
  obtain ⟨e, rfl⟩ := h
  exact e.bijective

private theorem cancel {f : H →L[ℂ] K} (h : f.IsInvertible) (x : H) :
    f.inverse (f x) = x := h.inverse_apply_eq.mpr rfl

private theorem undo {f : H →L[ℂ] K} (h : f.IsInvertible) (x : K) :
    f (f.inverse x) = x := (h.inverse_apply_eq.mp rfl).symm

private def ratio (f : I → H →L[ℂ] K) (s t : I) := (f s).inverse.comp (f t)
private def mu (P : I → H →L[ℂ] H) (s t : I) := P s * Ring.inverse (P t)
private def prodOp (f : I → H →L[ℂ] K) (g : I → K →L[ℂ] H) (s : I) := (g s).comp (f s)

private theorem ratio_apply {f : I → H →L[ℂ] K} (h : (f s).IsInvertible) (t : I) (x : H) :
    f s (ratio f s t x) = f t x := undo h _

private theorem mu_apply {P : I → H →L[ℂ] H} (h : (P t).IsInvertible) (s : I) (x : H) :
    mu P s t (P t x) = P s x := by
  rw [mu, ContinuousLinearMap.ringInverse_eq_inverse]
  exact congrArg (P s) (cancel h x)

private def Natural (S : Set I) (X : I → H →L[ℂ] H) (f : I → H →L[ℂ] K)
    (g : I → K →L[ℂ] H) : Prop :=
  ∀ s ∈ S, ∃ Z : K →L[ℂ] K, ∀ t ∈ S,
    (f t).comp (X s) = Z.comp (f t) ∧ (g t).comp Z = (X s).comp (g t)

variable {X P : I → H →L[ℂ] H} {f : I → H →L[ℂ] K} {g : I → K →L[ℂ] H}

private theorem nat_ratio (h : Natural S X f g) (hs : s ∈ S) (ht : t ∈ S) (hp : p ∈ S)
    (hf : (f s).IsInvertible) (x : H) : ratio f s t (X p x) = X p (ratio f s t x) := by
  obtain ⟨Z, hZ⟩ := h p hp
  apply (bij hf).1
  rw [ratio_apply hf]
  have h1 : ∀ y, f s (X p y) = Z (f s y) := DFunLike.congr_fun (hZ s hs).1
  rw [h1, ratio_apply hf]
  exact DFunLike.congr_fun (hZ t ht).1 _

private theorem nat_prod (h : Natural S X f g) (ht : t ∈ S) (hp : p ∈ S) (x : H) :
    prodOp f g t (X p x) = X p (prodOp f g t x) := by
  obtain ⟨Z, hZ⟩ := h p hp
  exact (congrArg (g t) (show f t (X p x) = Z (f t x) from
    DFunLike.congr_fun (hZ t ht).1 x)).trans (DFunLike.congr_fun (hZ t ht).2 _)

private theorem commute_ratio {Y : H →L[ℂ] H} (hs : (X s).IsInvertible)
    (h1 : ∀ x, Y (X s x) = X s (Y x)) (h2 : ∀ x, Y (X t x) = X t (Y x)) :
    Commute Y (ratio X s t) := by
  show Y * ratio X s t = ratio X s t * Y
  ext x
  change Y (ratio X s t x) = ratio X s t (Y x)
  apply (bij hs).1
  rw [← h1, ratio_apply hs, h2, ratio_apply hs]

variable {A : I → H →L[ℂ] K} {B : I → K →L[ℂ] H}
  {J : I → H →L[ℂ] W} {G : I → W →L[ℂ] H}
  {J' : I → K →L[ℂ] W} {G' : I → W →L[ℂ] K}

private theorem ratios_positive (hs : s ∈ S) (ht : t ∈ S)
    (ha : ∀ i ∈ S, (A i).IsInvertible) (hx : ∀ i ∈ S, (prodOp A B i).IsInvertible)
    (hj : (J s).IsInvertible) (hj' : (J' s).IsInvertible)
    (hp : (prodOp J G t).IsInvertible) (hq : (prodOp J' G' t).IsInvertible)
    (hn : Natural S (prodOp A B) J G) (hn' : Natural S (prodOp J G) A B)
    (hnn : Natural S (prodOp A B) A B)
    {c d : ℂ} (hc : c ≠ 0) (_hd : d ≠ 0)
    (h1 : ∀ i ∈ S, (J i).comp (B i) = c • J' i)
    (h2 : ∀ i ∈ S, (A i).comp (G i) = d • G' i) :
    (ratio J' s t).comp (A t) = (A s).comp (ratio J s t * ratio (prodOp A B) s t) ∧
    (mu (prodOp J' G') s t).comp ((A s).comp (ratio (prodOp A B) s t)) =
      (A s).comp (mu (prodOp J G) s t) := by
  let X := prodOp A B
  let P := prodOp J G
  let Q := prodOp J' G'
  have hJ (i) (hi : i ∈ S) (x : K) : J i (B i x) = c • J' i x :=
    DFunLike.congr_fun (h1 i hi) x
  have hG (i) (hi : i ∈ S) (x : W) : A i (G i x) = d • G' i x :=
    DFunLike.congr_fun (h2 i hi) x
  constructor
  · ext x
    change ratio J' s t (A t x) = A s (ratio J s t (ratio X s t x))
    apply (bij hj').1
    apply smul_right_injective _ hc
    dsimp only
    rw [ratio_apply hj', ← hJ s hs, ← hJ t ht]
    change J t (X t x) = J s (X s (ratio J s t (ratio X s t x)))
    rw [← nat_ratio hn hs ht hs hj, ratio_apply hj, ratio_apply (hx s hs)]
  · have law (i) (hi : i ∈ S) (x : H) :
        A s (P i (X i x)) = d • c • Q i (A s x) := by
      have hA (y : H) : A s y = A i (ratio A i s y) := (ratio_apply (ha i hi) s y).symm
      rw [hA, nat_ratio hn' hi hs hi (ha i hi), nat_ratio hnn hi hs hi (ha i hi)]
      change A i (G i (J i (B i (A i (ratio A i s x))))) = d • c • G' i (J' i (A s x))
      rw [ratio_apply (ha i hi), hJ i hi, hG i hi, map_smul]
    ext x
    obtain ⟨y, rfl⟩ := (bij hp).2 x
    obtain ⟨z, rfl⟩ := (bij (hx s hs)).2 y
    change mu Q s t (A s (ratio X s t (P t (X s z)))) = A s (mu P s t (P t (X s z)))
    have hX : ratio X s t (P t (X s z)) = P t (X t z) := by
      apply (bij (hx s hs)).1
      rw [ratio_apply (hx s hs), ← nat_prod hn ht hs, ← nat_prod hn ht ht,
        nat_prod hnn ht hs]
    rw [hX, law t ht, map_smul, map_smul, mu_apply hq, mu_apply hp, law s hs]

private theorem ratios_negative (hs : s ∈ S) (ht : t ∈ S)
    (ha : ∀ i ∈ S, (A i).IsInvertible) (hx : ∀ i ∈ S, (prodOp A B i).IsInvertible)
    (hj : (J s).IsInvertible) (hj' : (J' s).IsInvertible)
    (hp : (prodOp J G t).IsInvertible) (hq : (prodOp J' G' t).IsInvertible)
    (hn : Natural S (prodOp A B) J G) (hn' : Natural S (prodOp J G) A B)
    (hnn : Natural S (prodOp A B) A B)
    {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0)
    (h1 : ∀ i ∈ S, (J' i).comp (A i) = c • J i)
    (h2 : ∀ i ∈ S, (B i).comp (G' i) = d • G i) :
    (ratio J' s t).comp (A t) = (A s).comp (ratio J s t) ∧
    (mu (prodOp J' G') s t).comp (A s) =
      (A s).comp (mu (prodOp J G) s t * ratio (prodOp A B) s t) := by
  let X := prodOp A B
  let P := prodOp J G
  let Q := prodOp J' G'
  have hJ (i) (hi : i ∈ S) (x : H) : J' i (A i x) = c • J i x :=
    DFunLike.congr_fun (h1 i hi) x
  have hG (i) (hi : i ∈ S) (x : W) : B i (G' i x) = d • G i x :=
    DFunLike.congr_fun (h2 i hi) x
  constructor
  · ext x
    change ratio J' s t (A t x) = A s (ratio J s t x)
    apply (bij hj').1
    rw [ratio_apply hj', hJ t ht, hJ s hs, ratio_apply hj]
  · have law (i) (hi : i ∈ S) (x : H) :
        Q i (A s (X i x)) = c • d • A s (P i x) := by
      have hA (y : H) : A s y = A i (ratio A i s y) := (ratio_apply (ha i hi) s y).symm
      have invB : Function.Injective (B i) := by
        intro y z hyz
        obtain ⟨y, rfl⟩ := (bij (ha i hi)).2 y
        obtain ⟨z, rfl⟩ := (bij (ha i hi)).2 z
        exact congrArg (A i) ((bij (hx i hi)).1 hyz)
      rw [hA, nat_ratio hnn hi hs hi (ha i hi), hA (P i x), nat_ratio hn' hi hs hi (ha i hi)]
      apply invB
      change B i (G' i (J' i (A i (X i (ratio A i s x))))) = _
      rw [hJ i hi, map_smul, map_smul, hG i hi, map_smul, map_smul]
      exact congrArg (fun u : H => c • d • u) (nat_prod hn hi hi _)
    ext x
    obtain ⟨y, rfl⟩ := (bij hp).2 x
    change mu Q s t (A s (P t y)) = A s (mu P s t (ratio X s t (P t y)))
    have hX : ratio X s t (P t y) = P t (ratio X s t y) := by
      apply (bij (hx s hs)).1
      rw [ratio_apply (hx s hs), ← nat_prod hn ht hs, ratio_apply (hx s hs), nat_prod hn ht ht]
    rw [hX, mu_apply hp]
    apply smul_right_injective _ hc
    apply smul_right_injective _ hd
    dsimp only
    rw [smul_comm d c, smul_comm d c, ← map_smul, ← map_smul, ← law t ht, mu_apply hq,
      ← law s hs, ratio_apply (hx s hs)]

end Algebra

section Chamber
variable {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {v : a} {α : B} {P Q T : Finset B}

private theorem mem_pos {β : B} (hβ : β ∈ R) (x : a) :
    β ∈ posSet R x.val ↔ 0 < ⟪restrictedRoot a β, x⟫ := by
  rw [posSet, Finset.mem_filter, and_iff_right hβ, restrictedRoot,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

private theorem sides (hα : α ∈ R) (hv : restrictedRoot a α = v)
    (hP : P ∈ parabolics R a) (hQ : Q ∈ parabolics R a) (hT : T ∈ parabolics R a)
    (had : IsAdjacentAlong R a P Q v) :
    v ≠ 0 ∧ ∀ β ∈ R, (β ∈ P ↔ β ∈ Q) ∨
      ((α ∈ T → (β ∈ P ↔ β ∈ T)) ∧ (α ∉ T → (β ∈ Q ↔ β ∈ T))) := by
  obtain ⟨_, x, hx, rfl⟩ := Finset.mem_filter.mp hP
  obtain ⟨_, y, hy, rfl⟩ := Finset.mem_filter.mp hQ
  obtain ⟨_, z, hz, rfl⟩ := Finset.mem_filter.mp hT
  let X : a := ⟨x,hx.1⟩
  let Y : a := ⟨y,hy.1⟩
  let Z : a := ⟨z,hz.1⟩
  have hpos := simpleRoot_pos (h := X) had.1
  have hneg := simpleRoot_pos (h := Y) had.2.1
  rw [inner_neg_left, neg_pos] at hneg
  have hn : v ≠ 0 := by rintro rfl; simp at hpos
  have hNZ : ⟪v,Z⟫ ≠ 0 := by
    rw [← hv, restrictedRoot, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact hz.2 α hα (hv ▸ hn)
  refine ⟨hn, fun β hβ => ?_⟩
  by_cases hm : ∀ t : ℝ, restrictedRoot a β ≠ t • v
  · exact .inl (had.2.2 β hβ hm)
  push Not at hm
  obtain ⟨t, ht⟩ := hm
  right
  rw [mem_pos hα Z, hv, mem_pos hβ X, mem_pos hβ Y, mem_pos hβ Z, ht,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  constructor
  · intro h
    rw [mul_pos_iff_of_pos_right hpos, mul_pos_iff_of_pos_right h]
  · intro h
    have hlt := lt_of_le_of_ne (le_of_not_gt h) hNZ
    simp only [mul_pos_iff, hneg, hlt, hneg.not_gt, hlt.not_gt]

private theorem const_on_slice {Y V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ev : V →L[ℝ] ℝ) (f : V → Y)
    (h : ∀ᶠ x in 𝓝 (0 : V), ∀ᶠ d in 𝓝 (0 : V),
      ev d = 0 → f (x + d) = f x) (l : V) (hl : ev l = 1) :
    ∀ᶠ x in 𝓝 (0 : V), f (ev x • l) = f x := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp h
  have hc : Continuous (fun x : V => ev x • l) := by fun_prop
  have hh : Tendsto (fun x : V => ev x • l) (𝓝 0) (𝓝 0) := by
    simpa using (hc.tendsto 0)
  filter_upwards [Metric.ball_mem_nhds (0 : V) hε,
    hh (Metric.ball_mem_nhds _ hε)] with x hx hy
  let U := Metric.ball (0 : V) ε ∩ {y | ev y = ev x}
  have hV : Convex ℝ U := by
    refine (convex_ball (0 : V) ε).inter ?_
    intro y hy z hz b c _ _ hbc
    change ev y = ev x at hy
    change ev z = ev x at hz
    change ev (b • y + c • z) = ev x
    simp only [map_add, map_smul, hy, hz, ← add_smul,
      hbc, one_smul]
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hV.isPreconnected
  have hc' : IsLocallyConstant (fun y : U => f y.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro y
    have ht : Tendsto (fun z : U => z.val - y.val) (𝓝 y) (𝓝 0) := by
      have hcz : Continuous (fun z : U => z.val - y.val) := by fun_prop
      simpa using hcz.tendsto y
    filter_upwards [ht.eventually (hb y.val y.property.1)] with z hz
    have he : ev z.val = ev y.val := (show ev z.val = ev x from z.property.2).trans
      (show ev y.val = ev x from y.property.2).symm
    simpa [add_comm] using hz (by simp [map_sub, he])
  exact hc'.apply_eq_of_preconnectedSpace ⟨ev x • l, hy, by simp [hl, map_smul]⟩ ⟨x,hx,rfl⟩

omit [FiniteDimensional ℝ B] in
private theorem dual_slice {Y : Type*} (f : StrongDual ℝ a → Y)
    (h : ∀ᶠ x in 𝓝 (0 : StrongDual ℝ a), ∀ᶠ d in 𝓝 (0 : StrongDual ℝ a),
      d v = 0 → f (x + d) = f x) (l : StrongDual ℝ a) (hl : l v = 1) :
    ∀ᶠ x in 𝓝 (0 : StrongDual ℝ a), f (x v • l) = f x :=
  const_on_slice (ContinuousLinearMap.apply ℝ ℝ v) f h l hl

end Chamber
section Coordinates

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {P Q : SourceLevi X M}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {e : Weighted.HeightImage M.α ≃+ Λ} {τ : TemperedOmega.{u} M}
  {N : OpenSubgroup (rationalPoints X.G)} {S : Set (RealTorus Λ)}
  {H K H' K' : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup H'] [NormedSpace ℂ H']
  [NormedAddCommGroup K'] [NormedSpace ℂ K']
  {i : H →ₗ[ℂ] sections P e τ 0} {j : K →ₗ[ℂ] sections Q e τ 0}
  {i' : H' →ₗ[ℂ] sections P e τ 0} {j' : K' →ₗ[ℂ] sections Q e τ 0}
  {A : RealTorus Λ → H →L[ℂ] K}

private theorem change_coord [FiniteDimensional ℂ H] [FiniteDimensional ℂ H']
    (hi : FixedBlock P e τ N i) (hi' : FixedBlock P e τ N i') :
    ∃ b : H ≃L[ℂ] H', ∀ x, i' (b x) = i x := by
  have hr : i.range = i'.range := SetLike.ext fun f => (hi.2 f).trans (hi'.2 f).symm
  let b := (LinearEquiv.ofInjective i hi.1).trans (LinearEquiv.ofEq _ _ hr)
  let c := LinearEquiv.ofInjective i' hi'.1
  refine ⟨(b.trans c.symm).toContinuousLinearEquiv, fun x => ?_⟩
  exact congrArg Subtype.val (c.apply_symm_apply (b x))

private theorem regular_inv (h : IsStandardFamily P Q e τ N S i j A) :
    ∀ s ∈ S, (A s).IsInvertible := by
  obtain ⟨_, _, _, J, _, hr, he⟩ := h
  intro s hs
  rw [he s hs]
  exact (hr hs).2

private theorem reindex (h : IsStandardFamily P Q e τ N S i j A)
    (hi : FixedBlock P e τ N i') (hj : FixedBlock Q e τ N j')
    (b : H' ≃L[ℂ] H) (c : K ≃L[ℂ] K') (hb : ∀ x, i (b x) = i' x) (hc : ∀ x, j' (c x) = j x) :
    IsStandardFamily P Q e τ N S i' j' (fun s => c.toContinuousLinearMap.comp
      ((A s).comp b.toContinuousLinearMap)) := by
  obtain ⟨_, _, m, J, hJ, hr, he⟩ := h
  let L : (H →L[ℂ] K) →ₗ[ℂ] (H' →L[ℂ] K') :=
    { toFun := fun f => c.toContinuousLinearMap.comp (f.comp b.toContinuousLinearMap)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let J' : IntertwinerFraction Λ H' K' := ⟨J.num.mapRange L (map_zero L), J.den⟩
  have val (z : Λ → ℂ) : J'.value z = L (J.value z) := by
    change (laurent J.den z)⁻¹ • laurent (J.num.mapRange L (map_zero L)) z =
      L ((laurent J.den z)⁻¹ • laurent J.num z)
    rw [map_smul]
    unfold laurent
    rw [Finsupp.sum_mapRange_index (by simp)]
    simp only [Finsupp.sum, map_sum, map_smul]
  have equiv (z : ComplexTwist Λ) (f : H →L[ℂ] K) :
      StandardIntegral P Q e τ m i j z f ↔ StandardIntegral P Q e τ m i' j' z (L f) := by
    constructor
    · intro hf x k
      obtain ⟨g, hg, hg'⟩ := hf (b x) k
      refine ⟨g, ?_, ?_⟩
      · simpa only [hb] using hg
      · have eq : j' (L f x) = j (f (b x)) := hc _
        rw [eq]; exact hg'
    · intro hf x k
      obtain ⟨x,rfl⟩ := b.surjective x
      obtain ⟨g, hg, hg'⟩ := hf x k
      refine ⟨g, ?_, ?_⟩
      · simpa only [hb] using hg
      · have eq : j' (L f x) = j (f (b x)) := hc _
        rw [eq] at hg'; exact hg'
  have domains : {z | ∃ f, StandardIntegral P Q e τ m i' j' z f} =
      {z | ∃ f, StandardIntegral P Q e τ m i j z f} := by
    ext z
    constructor
    · rintro ⟨f,hf⟩
      let g := c.symm.toContinuousLinearMap.comp (f.comp b.symm.toContinuousLinearMap)
      have eq : L g = f := by ext; simp [L,g]
      exact ⟨g, (equiv z g).mpr (eq.symm ▸ hf)⟩
    · rintro ⟨f,hf⟩; exact ⟨_,(equiv z f).mp hf⟩
  refine ⟨hi, hj, m, J', ?_, ?_, ?_⟩
  · unfold IntertwinerFraction.Continues
    rw [domains]
    refine ⟨hJ.1, fun z hz hn => ?_⟩
    rw [val]; exact (equiv z _).mp (hJ.2 z hz hn)
  · intro s hs
    refine ⟨(hr hs).1, ?_⟩
    rw [IntertwinerFraction.imaginary, val]
    exact ContinuousLinearMap.isInvertible_equiv.comp
      ((hr hs).2.comp ContinuousLinearMap.isInvertible_equiv)
  · intro s hs
    dsimp only
    rw [he s hs, IntertwinerFraction.imaginary, IntertwinerFraction.imaginary, val]
    rfl

end Coordinates

section Blocks

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L L' P Q : SourceLevi X M}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {e : Weighted.HeightImage M.α ≃+ Λ} {τ : TemperedOmega.{u} M}
  {N : OpenSubgroup (rationalPoints X.G)} {S S' : Set (RealTorus Λ)}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {C : RationalChambers L e R a}
  {C' : RationalChambers L' e R a} {T : Finset B}

private theorem shift_zero (C : RationalChambers L e R a) : C.shift 0 = 0 := rfl

private theorem shift_add (C : RationalChambers L e R a) (x y : StrongDual ℝ a) :
    C.shift (x+y) = C.shift x + C.shift y := rfl

private theorem shift_continuous (C : RationalChambers L e R a) : Continuous C.shift := by
  have h : Continuous (fun x : StrongDual ℝ a => x.toLinearMap.comp C.realize.toLinearMap) := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro y
    change Continuous (fun x : StrongDual ℝ a => x (C.realize y))
    fun_prop
  exact QuotientAddGroup.continuous_mk.comp h

private theorem nearby (C : RationalChambers L e R a) (ho : IsOpen S)
    {s : RealTorus Λ} (hs : s ∈ S) : ∀ᶠ x in 𝓝 (0 : StrongDual ℝ a), s + C.shift x ∈ S := by
  have h : Continuous (fun x => s + C.shift x) := continuous_const.add (shift_continuous C)
  exact (h.tendsto 0).eventually (ho.eventually_mem (by simpa [shift_zero]))

private abbrev Bl (P : SourceLevi X M) {Λ : AddSubgroup E} (e : Weighted.HeightImage M.α ≃+ Λ)
    (τ : TemperedOmega.{u} M) (a : Submodule ℝ B) :=
  WeightBlock.{v,u,r,0} Λ (sections P e τ 0) a

private def PairData (P Q : SourceLevi X M) (e : Weighted.HeightImage M.α ≃+ Λ)
    (τ : TemperedOmega.{u} M) (N : OpenSubgroup (rationalPoints X.G)) (S : Set (RealTorus Λ))
    (D : Bl P e τ a) (T : Finset B) (σ : StrongDual ℝ a → RealTorus Λ) : Prop :=
  FiniteDimensional ℂ (D.K T) ∧ ∃ (j : D.K T →ₗ[ℂ] sections Q e τ 0),
    IsStandardFamily P Q e τ N S D.incl j (fun s => D.J s T 0) ∧
    IsStandardFamily Q P e τ N S j D.incl (fun s => D.opp s T 0) ∧
    ∀ s x, D.J (s + σ x) T 0 = D.J s T x ∧ D.opp (s + σ x) T 0 = D.opp s T x

private theorem pair {D : C.Block τ} (hd : C.IsWeightBlock τ N D S') (hS : S ⊆ S')
    (T : ↥(parabolics R a)) : PairData C.baseChart (C.chart T) e τ N S D T.val C.shift := by
  obtain ⟨fin, j, m, m', J, J', hj, hJ, hJ', _, _, hr, he⟩ := hd.2.2.2.2.2.1 T
  have hz (s) : D.J s T.val 0 = J.imaginary s ∧ D.opp s T.val 0 = J'.imaginary s := by
    simpa only [shift_zero, add_zero] using he s 0
  refine ⟨fin, j, ⟨hd.2.1, hj, m, J, hJ, fun _ hs => (hr (hS hs)).1, fun s _ => (hz s).1⟩,
    ⟨hj, hd.2.1, m', J', hJ', fun _ hs => (hr (hS hs)).2, fun s _ => (hz s).2⟩, ?_⟩
  intro s x
  rw [(hz _).1, (hz _).2, (he s x).1, (he s x).2]
  exact ⟨rfl,rfl⟩

variable {D : Bl P e τ a} {σ : StrongDual ℝ a → RealTorus Λ}
  {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
  {j : K →ₗ[ℂ] sections Q e τ 0}

private structure Realizes (D : Bl P e τ a) (T : Finset B) (σ : StrongDual ℝ a → RealTorus Λ)
    (A : RealTorus Λ → D.H →L[ℂ] K) (G : RealTorus Λ → K →L[ℂ] D.H) : Prop where
  forward : ∃ c : D.K T ≃L[ℂ] K, ∀ s x, A (s + σ x) = c.toContinuousLinearMap.comp (D.J s T x)
  prod : ∀ s x, prodOp A G (s + σ x) = RegularWeight.product a (D.J s) (D.opp s) T x
  rat : ∀ s x, ratio A s (s + σ x) = D.forwardRatio s T x
  ret : ∀ s x, mu (prodOp A G) s (s + σ x) = D.muRatio s T x

omit [FiniteDimensional ℝ B] in
private theorem arrows [FiniteDimensional ℂ K] (h : PairData P Q e τ N S D T σ)
    (hj : FixedBlock Q e τ N j) (hz : σ 0 = 0) :
    ∃ A G, IsStandardFamily P Q e τ N S D.incl j A ∧ IsStandardFamily Q P e τ N S j D.incl G ∧
      Realizes D T σ A G := by
  obtain ⟨fin, k, hk, hk', he⟩ := h
  obtain ⟨c,hc⟩ := change_coord hk.2.1 hj
  have hc' : ∀ x, k (c.symm x) = j x := fun x => by rw [← hc, c.apply_symm_apply]
  let A := fun s => c.toContinuousLinearMap.comp (D.J s T 0)
  let G := fun s => (D.opp s T 0).comp c.symm.toContinuousLinearMap
  have hA : IsStandardFamily P Q e τ N S D.incl j A :=
    reindex hk hk.1 hj (ContinuousLinearEquiv.refl ℂ D.H) c (fun _ => rfl) hc
  have hG : IsStandardFamily Q P e τ N S j D.incl G :=
    reindex hk' hj hk.1 c.symm (ContinuousLinearEquiv.refl ℂ D.H) hc' (fun _ => rfl)
  have hp (s) (x) : prodOp A G (s + σ x) = RegularWeight.product a (D.J s) (D.opp s) T x := by
    ext y
    simp [prodOp, A, G, (he s x).1, (he s x).2, RegularWeight.product]
  refine ⟨A, G, hA, hG, ⟨c, ?_⟩, hp, ?_, ?_⟩
  · intro s x
    unfold A
    rw [(he s x).1]
  · intro s x
    unfold ratio A WeightBlock.forwardRatio
    rw [(he s x).1, ContinuousLinearMap.inverse_equiv_comp]
    ext; simp
  · intro s x
    have h0 := hp s 0
    rw [hz, add_zero] at h0
    unfold mu WeightBlock.muRatio
    rw [h0, hp]

private theorem dcomp {H W Z : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}
    {f : V → W →L[ℂ] Z} {g : V → H →L[ℂ] W}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun t => (f t).comp (g t)) x := by
  have h : Differentiable ℂ (fun p : (W →L[ℂ] Z) × (H →L[ℂ] W) => p.1.comp p.2) :=
    differentiable_fst.clm_comp differentiable_snd
  exact ((h.restrictScalars ℝ) _).comp x (hf.prodMk hg)

variable [CharZero F] {s : RealTorus Λ} {v : a} {α : B}
  {p q t : ↥(parabolics R a)} {D₀ : C.Block τ}

private theorem self_constant (hc : StandardCompositionStatement.{u,v,r}) (hΛ : FullLattice Λ)
    (hN : N.toSubgroup ≤ C.baseChart.L.chart.K) [FiniteDimensional ℂ K]
    {i : K →ₗ[ℂ] sections (C.chart p) e τ 0} {A : RealTorus Λ → K →L[ℂ] K}
    (ha : IsStandardFamily (C.chart p) (C.chart p) e τ N S i i A) :
    ∀ s ∈ S, ∀ t ∈ S, A s = A t := by
  obtain ⟨c, _, he⟩ := hc C τ hΛ N hN S p p p (fun _ _ _ => Iff.rfl) i i i A A A ha ha ha
  have h (s) (hs : s ∈ S) (y : K) : A s y = c • y := by
    obtain ⟨x,rfl⟩ := (bij (regular_inv ha s hs)).2 y
    exact DFunLike.congr_fun (he s hs) x
  intro s hs t ht
  ext y
  exact (h s hs y).trans (h t ht y).symm

private theorem self_product (hc : StandardCompositionStatement.{u,v,r}) (hΛ : FullLattice Λ)
    (hd : C.IsWeightBlock τ N D₀ S') (hS : S ⊆ S') (hs : s ∈ S)
    {x : StrongDual ℝ a} (hx : s + C.shift x ∈ S) :
    RegularWeight.product a (D₀.J s) (D₀.opp s) C.A.base.val x =
      RegularWeight.product a (D₀.J s) (D₀.opp s) C.A.base.val 0 := by
  obtain ⟨A, G, ha, hg, hr⟩ := arrows (pair hd hS C.A.base) hd.2.1 (shift_zero C)
  have h1 := self_constant (C := C) (p := C.A.base) hc hΛ hd.1 ha _ hx _ hs
  have h2 := self_constant (C := C) (p := C.A.base) hc hΛ hd.1 hg _ hx _ hs
  rw [← hr.prod, ← hr.prod, shift_zero, add_zero]
  unfold prodOp
  rw [h1,h2]

omit [CharZero F] in
private theorem regular_data (hd : C.IsWeightBlock τ N D₀ S') (hs : s ∈ S') :
    RegularWeight.RegularData R a (D₀.J s) (D₀.opp s) :=
  (hd.2.2.2.2.2.2.2.2 s hs).1

private theorem on_wall (hc : StandardCompositionStatement.{u,v,r}) (hΛ : FullLattice Λ)
    (hd : C.IsWeightBlock τ N D₀ S') (hS : S ⊆ S') (ho : IsOpen S) (hs : s ∈ S)
    (had : IsAdjacentAlong R a C.A.base.val q.val v)
    {Y : RealTorus Λ → D₀.H →L[ℂ] D₀.H}
    (hy : ∀ s x, Y (s + C.shift x) = RegularWeight.product a (D₀.J s) (D₀.opp s) q.val x) :
    ∀ᶠ d in 𝓝 (0 : StrongDual ℝ a), d v = 0 → Y (s + C.shift d) = Y s := by
  obtain ⟨U,hu,hw⟩ := (regular_data hd (hS hs)).walls
  obtain ⟨_,b,hb⟩ := hw _ C.A.base.property _ q.property v had
  have h0 := hy s 0
  rw [shift_zero, add_zero] at h0
  filter_upwards [hu, nearby C ho hs] with d hdu hdS
  intro hv
  rw [hy, h0, (hb d hdu hv).2, (hb 0 (mem_of_mem_nhds hu) rfl).2,
    self_product hc hΛ hd hS hs hdS]

private theorem along_line (hc : StandardCompositionStatement.{u,v,r}) (hΛ : FullLattice Λ)
    (hd : C.IsWeightBlock τ N D₀ S') (hS : S ⊆ S') (ho : IsOpen S) (hs : s ∈ S)
    (had : IsAdjacentAlong R a C.A.base.val q.val v)
    {Y : RealTorus Λ → D₀.H →L[ℂ] D₀.H}
    (hy : ∀ s x, Y (s + C.shift x) = RegularWeight.product a (D₀.J s) (D₀.opp s) q.val x)
    {l : StrongDual ℝ a} (hl : l v = 1) :
    ∀ᶠ x in 𝓝 (0 : StrongDual ℝ a), Y (s + C.shift (x v • l)) = Y (s + C.shift x) := by
  refine dual_slice (v := v) (fun x => Y (s + C.shift x)) ?_ l hl
  filter_upwards [nearby C ho hs] with x hx
  filter_upwards [on_wall hc hΛ hd hS ho hx had hy] with d hd
  rw [shift_add, ← add_assoc]
  exact hd

variable {H W : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  [FiniteDimensional ℂ K] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {i₀ : H →ₗ[ℂ] sections (C.chart p) e τ 0} {i₁ : K →ₗ[ℂ] sections (C.chart q) e τ 0}
  {k : W →ₗ[ℂ] sections (C.chart t) e τ 0}
  {A : RealTorus Λ → H →L[ℂ] K} {G : RealTorus Λ → K →L[ℂ] H}
  {J : RealTorus Λ → H →L[ℂ] W} {O : RealTorus Λ → W →L[ℂ] H}
  {J' : RealTorus Λ → K →L[ℂ] W} {O' : RealTorus Λ → W →L[ℂ] K}

set_option maxHeartbeats 800000 in
private theorem compare (hc : StandardCompositionStatement.{u,v,r})
    (hn : StandardReturnStatement.{u,v,r}) (hΛ : FullLattice Λ)
    (hN : N.toSubgroup ≤ C.baseChart.L.chart.K) (hα : α ∈ R) (hv : restrictedRoot a α = v)
    (had : IsAdjacentAlong R a p.val q.val v)
    (ha : IsStandardFamily (C.chart p) (C.chart q) e τ N S i₀ i₁ A)
    (hg : IsStandardFamily (C.chart q) (C.chart p) e τ N S i₁ i₀ G)
    (hj : IsStandardFamily (C.chart p) (C.chart t) e τ N S i₀ k J)
    (ho : IsStandardFamily (C.chart t) (C.chart p) e τ N S k i₀ O)
    (hj' : IsStandardFamily (C.chart q) (C.chart t) e τ N S i₁ k J')
    (ho' : IsStandardFamily (C.chart t) (C.chart q) e τ N S k i₁ O')
    {y z : RealTorus Λ} (hs : s ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    Commute (ratio J s y) (ratio (prodOp A G) s z) ∧
    Commute (ratio (prodOp A G) s y) (ratio (prodOp A G) s z) ∧
    (α ∈ t.val →
      (ratio J' s y).comp (A y) = (A s).comp (ratio J s y * ratio (prodOp A G) s y) ∧
      (mu (prodOp J' O') s y).comp ((A s).comp (ratio (prodOp A G) s y)) =
        (A s).comp (mu (prodOp J O) s y)) ∧
    (α ∉ t.val →
      (ratio J' s y).comp (A y) = (A s).comp (ratio J s y) ∧
      (mu (prodOp J' O') s y).comp (A s) =
        (A s).comp (mu (prodOp J O) s y * ratio (prodOp A G) s y)) := by
  have n₁ : Natural S (prodOp A G) J O :=
    hn C τ hΛ N hN S p q t i₀ i₁ k A G J O ha hg hj ho
  have n₂ : Natural S (prodOp J O) A G :=
    hn C τ hΛ N hN S p t q i₀ k i₁ J O A G hj ho ha hg
  have n₃ : Natural S (prodOp A G) A G :=
    hn C τ hΛ N hN S p q q i₀ i₁ i₁ A G A G ha hg ha hg
  have ia := regular_inv ha
  have ix : ∀ w ∈ S, (prodOp A G w).IsInvertible := fun w hw =>
    (regular_inv hg w hw).comp (ia w hw)
  have ij := regular_inv hj s hs
  have ij' := regular_inv hj' s hs
  have ip : (prodOp J O y).IsInvertible := (regular_inv ho y hy).comp (regular_inv hj y hy)
  have ip' : (prodOp J' O' y).IsInvertible := (regular_inv ho' y hy).comp (regular_inv hj' y hy)
  have side := (sides hα hv p.property q.property t.property had).2
  refine ⟨commute_ratio (ix s hs) (nat_ratio n₁ hs hy hs ij) (nat_ratio n₁ hs hy hz ij),
    ?_, ?_, ?_⟩
  · have nc (w) (hw : w ∈ S) (x : H) :
        ratio (prodOp A G) s y (prodOp A G w x) = prodOp A G w (ratio (prodOp A G) s y x) := by
      apply (bij (ix s hs)).1
      rw [ratio_apply (ix s hs), nat_prod n₃ hy hw, nat_prod n₃ hs hw, ratio_apply (ix s hs)]
    exact commute_ratio (ix s hs) (nc s hs) (nc z hz)
  · intro h
    have path (β) (hβ : β ∈ R) (he : β ∈ q.val ↔ β ∈ t.val) : β ∈ q.val ↔ β ∈ p.val := by
      rcases side β hβ with e | e
      · exact e.symm
      · exact he.trans (e.1 h).symm
    obtain ⟨c,hc₁,h₁⟩ := hc C τ hΛ N hN S q p t path i₁ i₀ k G J J' hg hj hj'
    obtain ⟨d,hc₂,h₂⟩ := hc C τ hΛ N hN S t p q
      (fun β hβ he => he.trans (path β hβ he.symm)) k i₀ i₁ O A O' ho ha ho'
    exact ratios_positive hs hy ia ix ij ij' ip ip' n₁ n₂ n₃ hc₁ hc₂ h₁ h₂
  · intro h
    have path (β) (hβ : β ∈ R) (he : β ∈ p.val ↔ β ∈ t.val) : β ∈ p.val ↔ β ∈ q.val := by
      rcases side β hβ with e | e
      · exact e
      · exact he.trans (e.2 h).symm
    obtain ⟨c,hc₁,h₁⟩ := hc C τ hΛ N hN S p q t path i₀ i₁ k A J' J ha hj' hj
    obtain ⟨d,hc₂,h₂⟩ := hc C τ hΛ N hN S t q p
      (fun β hβ he => he.trans (path β hβ he.symm)) k i₁ i₀ O' G O ho' hg ho
    exact ratios_negative hs hy ia ix ij ij' ip ip' n₁ n₂ n₃ hc₁ hc₂ h₁ h₂

private theorem along {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : V → Z} (hf : DifferentiableAt ℝ f 0) (l : V) :
    DifferentiableAt ℝ (fun r : ℝ => f (r • l)) 0 := by
  have hline : DifferentiableAt ℝ (fun r : ℝ => r • l) 0 := differentiableAt_id.smul_const l
  have hh : DifferentiableAt ℝ f ((0 : ℝ) • l) := by rwa [zero_smul]
  exact hh.comp (0 : ℝ) hline

omit [CharZero F] [FiniteDimensional ℂ K] in
private theorem smooth (hd : C.IsWeightBlock τ N D₀ S') (hs : s ∈ S')
    {A : RealTorus Λ → D₀.H →L[ℂ] K} {G : RealTorus Λ → K →L[ℂ] D₀.H}
    (hr : Realizes D₀ q.val C.shift A G) (l : StrongDual ℝ a) :
    ContinuousAt (fun x => A (s + C.shift x)) 0 ∧
      DifferentiableAt ℝ (fun r : ℝ => ratio (prodOp A G) s (s + C.shift (r • l))) 0 := by
  have h := (regular_data hd hs).smooth.self_of_nhds _ q.property
  have h₁ := h.1.differentiableAt (by simp)
  have h₂ := h.2.differentiableAt (by simp)
  obtain ⟨c,hc⟩ := hr.forward
  constructor
  · simp only [hc]
    exact (dcomp (differentiableAt_const c.toContinuousLinearMap) h₁).continuousAt
  · have hprod : DifferentiableAt ℝ (RegularWeight.product a (D₀.J s) (D₀.opp s) q.val) 0 :=
      dcomp h₂ h₁
    have hp := along hprod l
    simp only [ratio, hr.prod]
    exact dcomp (differentiableAt_const _) hp

set_option maxHeartbeats 1400000 in
private theorem wall (hc : StandardCompositionStatement.{u,v,r})
    (hn : StandardReturnStatement.{u,v,r}) (hΛ : FullLattice Λ)
    (hα : α ∈ R) (hv : restrictedRoot a α = v)
    (had : IsAdjacentAlong R a C.A.base.val q.val v)
    (hd : C.IsWeightBlock τ N D₀ S') (hS : S ⊆ S') (ho : IsOpen S) (hs : s ∈ S)
    {D₁ : Bl (C.chart q) e τ a}
    (hd' : ∀ t : ↥(parabolics R a), PairData (C.chart q) (C.chart t) e τ N S D₁ t.val C.shift)
    {A : RealTorus Λ → D₀.H →L[ℂ] D₁.H} {G : RealTorus Λ → D₁.H →L[ℂ] D₀.H}
    (ha : IsStandardFamily C.baseChart (C.chart q) e τ N S D₀.incl D₁.incl A)
    (hg : IsStandardFamily (C.chart q) C.baseChart e τ N S D₁.incl D₀.incl G)
    (hr : Realizes D₀ q.val C.shift A G) :
    ∃ U, D₀.WallTransport D₁ s R α v (fun x => A (s + C.shift x)) U := by
  have hne := (sides hα hv C.A.base.property q.property q.property had).1
  let l : StrongDual ℝ a := ⟪v,v⟫⁻¹ • innerSL ℝ v
  have hl : l v = 1 := by
    simp only [l, smul_apply, innerSL_apply_apply, smul_eq_mul]
    exact inv_mul_cancel₀ (real_inner_self_pos.mpr hne).ne'
  let Y := prodOp A G
  have hi := regular_inv ha s hs
  have hy : (Y s).IsInvertible := (regular_inv hg s hs).comp hi
  obtain ⟨hcont,hdiff⟩ := smooth hd (hS hs) hr l
  refine ⟨fun r => ratio Y s (s + C.shift (r • l)), hcont, ?_, ?_, hdiff, ?_⟩
  · simpa only [shift_zero, add_zero]
  · simp only [zero_smul, shift_zero, add_zero]
    ext x
    exact cancel hy x
  have hline : Tendsto (fun x : StrongDual ℝ a => ((2 : ℝ)⁻¹ * x v) • l) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun x : StrongDual ℝ a => ((2 : ℝ)⁻¹ * x v) • l) := by fun_prop
    simpa using h.tendsto 0
  filter_upwards [nearby C ho hs, hline.eventually (nearby C ho hs),
    along_line hc hΛ hd hS ho hs had hr.prod hl] with x hx hx' he
  intro T hT
  let t : ↥(parabolics R a) := ⟨T,hT⟩
  have ht := pair hd hS t
  have : FiniteDimensional ℂ (D₀.K t.val) := ht.1
  obtain ⟨k,hk⟩ := ht.2
  obtain ⟨J,O,hj,hO,hJ⟩ := arrows ht hk.1.2.1 (shift_zero C)
  obtain ⟨J',O',hj',hO',hJ'⟩ := arrows (hd' t) hk.1.2.1 (shift_zero C)
  have h := compare (C := C) (p := C.A.base) (q := q) (t := t) hc hn hΛ hd.1 hα hv had
    ha hg hj hO hj' hO' hs hx hx'
  have hxy : ratio Y s (s + C.shift (x v • l)) = ratio Y s (s + C.shift x) :=
    congrArg (fun f => (Y s).inverse.comp f) he
  rw [hJ.rat, hJ'.rat, hJ.ret, hJ'.ret] at h
  simp only [shift_zero, add_zero, hxy]
  exact h

set_option maxHeartbeats 900000 in
private theorem transport_at (hc : StandardCompositionStatement.{u,v,r})
    (hn : StandardReturnStatement.{u,v,r}) (hu : StandardActionStatement.{u,v,r})
    (hΛ : FullLattice Λ) (hX : AdmissibleCharacter X) (hα : α ∈ R) (hv : restrictedRoot a α = v)
    (had : IsAdjacentAlong R a C.A.base.val q.val v)
    (hd : C.IsWeightBlock τ N D₀ S') (hS : S ⊆ S') (ho : IsOpen S) (hs : s ∈ S)
    (he : P = C.chart q) {D₁ : Bl P e τ a}
    (hi : FixedBlock P e τ N D₁.incl)
    (hd' : ∀ t : ↥(parabolics R a), PairData P (C.chart t) e τ N S D₁ t.val C.shift) :
    ∀ I U I' U', SameRestriction C.baseChart e τ I → Induces C.baseChart e τ I U →
      SameRestriction P e τ I' → Induces P e τ I' U' →
    ∃ A Z, D₀.WallTransport D₁ s R α v A Z ∧
      ∀ f (T : C.Space τ →ₗ[ℂ] D₀.H) (T' : sections P e τ 0 →ₗ[ℂ] D₁.H),
        (U.integrated X.D.dg s f).val = D₀.incl.comp T →
        (U'.integrated X.D.dg s f).val = D₁.incl.comp T' →
        (T'.comp D₁.incl).comp (A 0).toLinearMap = (A 0).toLinearMap.comp (T.comp D₀.incl) := by
  subst P
  intro I U I' U' hI hU hI' hU'
  obtain ⟨A,G,ha,hg,hr⟩ := arrows (pair hd hS q) hi (shift_zero C)
  obtain ⟨Z,hZ⟩ := wall hc hn hΛ hα hv had hd hS ho hs hd' ha hg hr
  refine ⟨_, Z, hZ, ?_⟩
  simp only [shift_zero, add_zero]
  exact hu C τ hΛ hX N hd.1 S C.A.base q D₀.incl D₁.incl A ha I U I' U' hI hU hI' hU' s hs

end Blocks

end Transport

open Transport in
set_option maxHeartbeats 1000000 in
/-- The standard operator identities give the transport witnesses on the common regular locus. -/
theorem adjacentTransportReduction : AdjacentTransportReductionStatement.{u,v,r} := by
  intro hc hn hu F _ _ _ _ _ X M L L' E _ _ Λ e B _ _ _ R a C C' hΛ hX he hr
    α hα v hv had τ N D S D' S' hd hd' I U I' U' hI hU hI' hU'
  have hchart (t : ↥(parabolics R a)) : C'.chart t = C.chart t := by
    unfold RationalChambers.chart
    congr 1
    exact congrFun he t
  have hshift : C'.shift = C.shift := by
    funext x
    unfold RationalChambers.shift
    rw [hr]
  have ho := hd.2.2.1.inter hd'.2.2.1
  have hpair (t : ↥(parabolics R a)) :
      PairData C'.baseChart (C.chart t) e τ N (S ∩ S') D' t.val C.shift := by
    rw [← hchart t, ← hshift]
    exact pair hd' Set.inter_subset_right t
  refine (hd.2.2.2.1.inter_of_isOpen_left hd'.2.2.2.1 hd.2.2.1).mono ?_
  intro s hs
  refine ⟨hs.1,hs.2,?_⟩
  exact transport_at (C := C) (q := C'.A.base) hc hn hu hΛ hX hα hv had hd Set.inter_subset_left
    ho hs (hchart C'.A.base) hd'.2.1 hpair I U I' U' hI hU hI' hU'

end Langlands.Stabilization.Local.WeightedPadic

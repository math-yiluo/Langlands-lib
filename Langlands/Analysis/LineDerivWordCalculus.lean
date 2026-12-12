import Langlands.Analysis.DirectionalDerivativeWord

/-!
# Calculus of iterated directional derivatives along words

Rules for `lineDerivWord`: concatenation of words is composition (`lineDerivWord_append`);
on an open set where `h` is smooth the iterated derivatives are smooth
(`contDiffOn_lineDerivWord`) and do not depend on the order of the word
(`lineDerivWord_perm`, from the symmetry of second derivatives); affine changes of variables
map the word (`lineDerivWord_comp_affine`); on a product `V × W` the derivatives along the
first and second factors are derivatives of slices (`lineDerivWord_inl_append_inr`). The norm
of the iterated derivative bounds the iterated directional derivatives
(`norm_lineDerivWord_le`), it is controlled under affine changes of variables
(`norm_iteratedFDeriv_comp_affine_le`), and on a product of finite-dimensional spaces by the
iterated derivatives of slices along words of basis vectors
(`norm_iteratedFDeriv_prod_le_of_basis`).
-/

noncomputable section

open Filter Topology Set

open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Concatenating words composes the iterated directional derivatives. -/
theorem lineDerivWord_append (l₁ l₂ : List V) (h : V → F) :
    lineDerivWord (l₁ ++ l₂) h = lineDerivWord l₁ (lineDerivWord l₂ h) :=
  List.foldr_append

/-- The directional derivative of a function differentiable at `z` is its derivative
applied to the direction. -/
theorem lineDerivWord_singleton_of_differentiableAt {g : V → F} {z : V}
    (hg : DifferentiableAt ℝ g z) (Y : V) : lineDerivWord [Y] g z = fderiv ℝ g z Y := by
  have hline : HasDerivAt (fun t : ℝ => z + t • Y) Y 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const Y).const_add z
  exact (hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).deriv

/-- On an open set where `h` is smooth, so are its iterated directional derivatives. -/
theorem contDiffOn_lineDerivWord {A : Set V} (hA : IsOpen A) {h : V → F}
    (hh : ContDiffOn ℝ ∞ h A) (word : List V) : ContDiffOn ℝ ∞ (lineDerivWord word h) A := by
  induction word with
  | nil => exact hh
  | cons Y word ih =>
    have hd := (contDiffOn_infty_iff_fderiv_of_isOpen hA).1 ih
    refine (hd.2.clm_apply (contDiffOn_const (c := Y))).congr fun z hz => ?_
    exact lineDerivWord_singleton_of_differentiableAt
      ((hd.1 z hz).differentiableAt (hA.mem_nhds hz)) Y

/-- **Symmetry of second directional derivatives** on an open set of smoothness. -/
theorem lineDerivWord_pair_comm {A : Set V} (hA : IsOpen A) {g : V → F}
    (hg : ContDiffOn ℝ ∞ g A) (x y : V) {z : V} (hz : z ∈ A) :
    lineDerivWord [x, y] g z = lineDerivWord [y, x] g z := by
  have hd := (contDiffOn_infty_iff_fderiv_of_isOpen hA).1 hg
  have hd2 := (contDiffOn_infty_iff_fderiv_of_isOpen hA).1 hd.2
  have hD : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) z :=
    ((hd2.1 z hz).differentiableAt (hA.mem_nhds hz)).hasFDerivAt
  have key : ∀ a b : V, lineDerivWord [a, b] g z = fderiv ℝ (fderiv ℝ g) z a b := by
    intro a b
    have hev : lineDerivWord [b] g =ᶠ[𝓝 z] fun w => fderiv ℝ g w b := by
      filter_upwards [hA.mem_nhds hz] with w hw
      exact lineDerivWord_singleton_of_differentiableAt
        ((hd.1 w hw).differentiableAt (hA.mem_nhds hw)) b
    have hcomp : HasFDerivAt (fun w => fderiv ℝ g w b)
        ((ContinuousLinearMap.apply ℝ F b).comp (fderiv ℝ (fderiv ℝ g) z)) z :=
      (ContinuousLinearMap.apply ℝ F b).hasFDerivAt.comp z hD
    rw [show lineDerivWord [a, b] g = lineDerivWord [a] (lineDerivWord [b] g) from rfl,
      (lineDerivWord_eventuallyEq [a] hev).eq_of_nhds,
      lineDerivWord_singleton_of_differentiableAt hcomp.differentiableAt, hcomp.fderiv]
    rfl
  rw [key, key]
  exact ((hg.contDiffAt (hA.mem_nhds hz)).isSymmSndFDerivAt (by simp)) x y

/-- **Order independence**: on an open set where `h` is smooth, the iterated directional
derivative along a word depends only on the word up to permutation. -/
theorem lineDerivWord_perm {A : Set V} (hA : IsOpen A) {h : V → F}
    (hh : ContDiffOn ℝ ∞ h A) {l₁ l₂ : List V} (hp : l₁.Perm l₂) :
    ∀ z ∈ A, lineDerivWord l₁ h z = lineDerivWord l₂ h z := by
  induction hp with
  | nil => exact fun _ _ => rfl
  | @cons x m₁ m₂ _ ih =>
    intro z hz
    have hev : lineDerivWord m₁ h =ᶠ[𝓝 z] lineDerivWord m₂ h := by
      filter_upwards [hA.mem_nhds hz] with w hw using ih w hw
    exact (lineDerivWord_eventuallyEq [x] hev).eq_of_nhds
  | swap x y l =>
    intro z hz
    rw [show y :: x :: l = [y, x] ++ l from rfl, show x :: y :: l = [x, y] ++ l from rfl,
      lineDerivWord_append, lineDerivWord_append]
    exact lineDerivWord_pair_comm hA (contDiffOn_lineDerivWord hA hh l) y x hz
  | trans _ _ ih₁ ih₂ => exact fun z hz => (ih₁ z hz).trans (ih₂ z hz)

/-- **Affine change of variables**: for a linear map `T`,
`∂(u)(h ∘ (c + T ·))(z) = ∂(T u) h (c + T z)`. -/
theorem lineDerivWord_comp_affine (T : V →ₗ[ℝ] W) (c : W) (h : W → F) (word : List V)
    (z : V) :
    lineDerivWord word (fun v => h (c + T v)) z = lineDerivWord (word.map T) h (c + T z) := by
  induction word generalizing z with
  | nil => rfl
  | cons Y word ih =>
    rw [List.map_cons, lineDerivWord_cons, lineDerivWord_cons]
    simp only [ih, map_add, map_smul, add_assoc]

/-- Derivatives along vectors of the first factor are derivatives of the slice. -/
theorem lineDerivWord_map_inl (G : V × W → F) (us : List V) (q : V × W) :
    lineDerivWord (us.map fun u => (u, (0 : W))) G q =
      lineDerivWord us (fun e => G (e, q.2)) q.1 := by
  have h := lineDerivWord_comp_affine (LinearMap.inl ℝ V W) ((0 : V), q.2) G us q.1
  simp only [LinearMap.coe_inl, Prod.mk_add_mk, zero_add, add_zero] at h
  exact h.symm

/-- Derivatives along vectors of the second factor are derivatives of the slice. -/
theorem lineDerivWord_map_inr (G : V × W → F) (vs : List W) (q : V × W) :
    lineDerivWord (vs.map fun v => ((0 : V), v)) G q =
      lineDerivWord vs (fun a => G (q.1, a)) q.2 := by
  have h := lineDerivWord_comp_affine (LinearMap.inr ℝ V W) (q.1, (0 : W)) G vs q.2
  simp only [LinearMap.coe_inr, Prod.mk_add_mk, zero_add, add_zero] at h
  exact h.symm

/-- **Slices**: derivatives along `(u, 0)` after derivatives along `(0, v)` are iterated
derivatives of the slices. -/
theorem lineDerivWord_inl_append_inr (Θ : V × W → F) (us : List V) (vs : List W)
    (p : V × W) :
    lineDerivWord ((us.map fun u => (u, (0 : W))) ++ vs.map fun v => ((0 : V), v)) Θ p =
      lineDerivWord us (fun e => lineDerivWord vs (fun a => Θ (e, a)) p.2) p.1 := by
  rw [lineDerivWord_append, lineDerivWord_map_inl]
  congr 1
  funext e
  exact lineDerivWord_map_inr Θ vs (e, p.2)

/-- The iterated derivative bounds the iterated directional derivatives. -/
theorem norm_lineDerivWord_le {A : Set V} (hA : IsOpen A) {h : V → F}
    (hh : ContDiffOn ℝ ∞ h A) (word : List V) {z : V} (hz : z ∈ A) :
    ‖lineDerivWord word h z‖ ≤
      ‖iteratedFDeriv ℝ word.length h z‖ * ∏ i, ‖word.get i‖ := by
  conv_lhs => rw [← List.ofFn_get word]
  rw [lineDerivWord_ofFn hA hh _ _ z hz]
  exact ContinuousMultilinearMap.le_opNorm _ _

/-- **Affine changes of variables** multiply the norm of the `k`-th derivative by at most
`‖T‖ ^ k`. -/
theorem norm_iteratedFDeriv_comp_affine_le {A : Set W} (hA : IsOpen A) {h : W → F}
    (hh : ContDiffOn ℝ ∞ h A) (T : V →L[ℝ] W) (c : W) {z : V} (hz : c + T z ∈ A) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun v => h (c + T v)) z‖ ≤
      ‖iteratedFDeriv ℝ k h (c + T z)‖ * ‖T‖ ^ k := by
  have hcont : Continuous fun v : V => c + T v := continuous_const.add T.continuous
  have hB : IsOpen ((fun v : V => c + T v) ⁻¹' A) := hA.preimage hcont
  have hhB : ContDiffOn ℝ ∞ (fun v => h (c + T v)) ((fun v : V => c + T v) ⁻¹' A) :=
    hh.comp (contDiff_const.add T.contDiff).contDiffOn (fun v hv => hv)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  rw [← lineDerivWord_ofFn hB hhB k m z hz]
  rw [show lineDerivWord (List.ofFn m) (fun v => h (c + T v)) z =
      lineDerivWord ((List.ofFn m).map (T : V →ₗ[ℝ] W)) h (c + T z) from
    lineDerivWord_comp_affine (T : V →ₗ[ℝ] W) c h _ z, List.map_ofFn,
    lineDerivWord_ofFn hA hh k _ _ hz]
  calc ‖iteratedFDeriv ℝ k h (c + T z) (⇑(T : V →ₗ[ℝ] W) ∘ m)‖
      ≤ ‖iteratedFDeriv ℝ k h (c + T z)‖ * ∏ i, ‖T (m i)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ ‖iteratedFDeriv ℝ k h (c + T z)‖ * ∏ i, (‖T‖ * ‖m i‖) := by
        gcongr with i
        exact T.le_opNorm (m i)
    _ = ‖iteratedFDeriv ℝ k h (c + T z)‖ * ‖T‖ ^ k * ∏ i, ‖m i‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          mul_assoc]

/-- A word of basis vectors of `V × W` reordered: first the vectors of the first factor, then
those of the second. -/
theorem map_prod_basis_perm {ι κ : Type*} (bV : Module.Basis ι ℝ V)
    (bW : Module.Basis κ ℝ W) (l : List (ι ⊕ κ)) :
    (l.map fun i => bV.prod bW i).Perm
      (((l.filterMap Sum.getLeft?).map bV).map (fun u => (u, (0 : W))) ++
        ((l.filterMap Sum.getRight?).map bW).map (fun v => ((0 : V), v))) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons i l ih =>
    cases i with
    | inl i =>
      have hb : bV.prod bW (Sum.inl i) = (bV i, 0) :=
        Prod.ext (bV.prod_apply_inl_fst bW i) (bV.prod_apply_inl_snd bW i)
      simp only [List.map_cons, List.filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl,
        List.cons_append, hb]
      exact ih.cons _
    | inr j =>
      have hb : bV.prod bW (Sum.inr j) = (0, bW j) :=
        Prod.ext (bV.prod_apply_inr_fst bW j) (bV.prod_apply_inr_snd bW j)
      simp only [List.map_cons, List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr, hb]
      exact (ih.cons _).trans List.perm_middle.symm

/-- **Basis bound on a product**: on a product of finite-dimensional spaces, the norm of the
`k`-th derivative of a function smooth on an open set is bounded through the iterated
derivatives of its slices along words of basis vectors, first along the second factor, then
along the first. -/
theorem norm_iteratedFDeriv_prod_le_of_basis [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (bV : Module.Basis ι ℝ V) (bW : Module.Basis κ ℝ W) {A : Set (V × W)} (hA : IsOpen A)
    {Θ : V × W → F} (hΘ : ContDiffOn ℝ ∞ Θ A) {p : V × W} (hp : p ∈ A) (k : ℕ) {K : ℝ}
    (hK : 0 ≤ K)
    (hbd : ∀ r : Fin k → ι ⊕ κ,
      ‖lineDerivWord (((List.ofFn r).filterMap Sum.getLeft?).map bV)
        (fun e => lineDerivWord (((List.ofFn r).filterMap Sum.getRight?).map bW)
          (fun a => Θ (e, a)) p.2) p.1‖ ≤ K) :
    ‖iteratedFDeriv ℝ k Θ p‖ ≤
      (∑ j, ‖LinearMap.toContinuousLinearMap ((bV.prod bW).coord j)‖) ^ k * K := by
  refine norm_le_of_forall_basis_le (bV.prod bW) _ hK fun r => ?_
  rw [← lineDerivWord_ofFn hA hΘ k (fun i => bV.prod bW (r i)) p hp,
    show (List.ofFn fun i => bV.prod bW (r i)) = (List.ofFn r).map fun i => bV.prod bW i from
      List.map_ofFn.symm,
    lineDerivWord_perm hA hΘ (map_prod_basis_perm bV bW (List.ofFn r)) p hp,
    lineDerivWord_inl_append_inr]
  exact hbd r

/-- **Leibniz bound for a product with an affine pullback.** For
`g(z) = K₀ · φ(z) · Θ(c + T z)` with `φ` smooth and `Θ` smooth on an open set containing `c`,
the iterated directional derivative of `g` at `0` along a word of length `n` is bounded by
`‖K₀‖ ∏ ‖Yᵢ‖ ∑_{i ≤ n} (n choose i) ‖D^i φ(0)‖ ‖T‖^{n−i} M^{n−i} ∑_q ‖∂_q Θ(c)‖`, where `q`
runs over the words of length `n − i` of basis vectors of `V × W`, `∂_q Θ(c)` is the iterated
derivative of the slices of `Θ` along the corresponding basis vectors (first those of `W`,
then those of `V`), and `M` is the sum of the norms of the coordinate functionals. -/
theorem norm_lineDerivWord_mul_comp_affine_le {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (bV : Module.Basis ι ℝ V) (bW : Module.Basis κ ℝ W) {A : Set (V × W)} (hA : IsOpen A)
    {Θ : V × W → ℂ} (hΘ : ContDiffOn ℝ ∞ Θ A) (T : U →L[ℝ] V × W) {c : V × W} (hc : c ∈ A)
    {φ : U → ℂ} (hφ : ContDiff ℝ ∞ φ) (K₀ : ℂ) (word : List U) :
    ‖lineDerivWord word (fun z => K₀ * (φ z * Θ (c + T z))) 0‖ ≤
      ‖K₀‖ * ((∏ i, ‖word.get i‖) * ∑ i ∈ Finset.range (word.length + 1),
        (word.length.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ 0‖ *
          (‖T‖ ^ (word.length - i) *
            ((∑ j, ‖LinearMap.toContinuousLinearMap ((bV.prod bW).coord j)‖) ^
                (word.length - i) *
              ∑ q : Fin (word.length - i) → ι ⊕ κ,
                ‖lineDerivWord (((List.ofFn q).filterMap Sum.getLeft?).map bV)
                  (fun e => lineDerivWord (((List.ofFn q).filterMap Sum.getRight?).map bW)
                    (fun a => Θ (e, a)) c.2) c.1‖))) := by
  set n := word.length with hn
  have hcont : Continuous fun z : U => c + T z := continuous_const.add T.continuous
  set B := (fun z : U => c + T z) ⁻¹' A with hBdef
  have hB : IsOpen B := hA.preimage hcont
  have h0 : (0 : U) ∈ B := by
    change c + T 0 ∈ A
    rwa [map_zero, add_zero]
  have hΘB : ContDiffOn ℝ ∞ (fun z => Θ (c + T z)) B :=
    hΘ.comp (contDiff_const.add T.contDiff).contDiffOn (fun z hz => hz)
  have hh : ContDiffOn ℝ ∞ (fun z => φ z * Θ (c + T z)) B := hφ.contDiffOn.mul hΘB
  have hg : ContDiffOn ℝ ∞ (fun z => K₀ * (φ z * Θ (c + T z))) B := contDiffOn_const.mul hh
  have hle : ∀ m : ℕ, ((m : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun m =>
    (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top m)).le
  have h1 : ‖lineDerivWord word (fun z => K₀ * (φ z * Θ (c + T z))) 0‖ ≤
      ‖K₀‖ * (‖iteratedFDeriv ℝ n (fun z => φ z * Θ (c + T z)) 0‖ * ∏ i, ‖word.get i‖) := by
    conv_lhs => rw [← List.ofFn_get word]
    rw [lineDerivWord_ofFn hB hg _ _ 0 h0]
    have hat : ContDiffAt ℝ n (fun z => φ z * Θ (c + T z)) 0 :=
      (hh.contDiffAt (hB.mem_nhds h0)).of_le (hle n)
    rw [show (fun z => K₀ * (φ z * Θ (c + T z))) = fun z => K₀ • (φ z * Θ (c + T z)) from rfl,
      iteratedFDeriv_const_smul_apply' hat, smul_apply, norm_smul]
    gcongr
    exact ContinuousMultilinearMap.le_opNorm _ _
  have h2 : ‖iteratedFDeriv ℝ n (fun z => φ z * Θ (c + T z)) 0‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ 0‖ *
        ‖iteratedFDeriv ℝ (n - i) (fun z => Θ (c + T z)) 0‖ := by
    calc ‖iteratedFDeriv ℝ n (fun z => φ z * Θ (c + T z)) 0‖
        = ‖iteratedFDerivWithin ℝ n (fun z => φ z * Θ (c + T z)) B 0‖ := by
          rw [iteratedFDerivWithin_of_isOpen _ hB h0]
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i φ B 0‖ *
            ‖iteratedFDerivWithin ℝ (n - i) (fun z => Θ (c + T z)) B 0‖ :=
          norm_iteratedFDerivWithin_mul_le hφ.contDiffOn hΘB hB.uniqueDiffOn h0 (hle n)
      _ = _ := Finset.sum_congr rfl fun i _ => by
          rw [iteratedFDerivWithin_of_isOpen _ hB h0, iteratedFDerivWithin_of_isOpen _ hB h0]
  have h3 : ∀ k : ℕ, ‖iteratedFDeriv ℝ k (fun z => Θ (c + T z)) 0‖ ≤
      ‖T‖ ^ k * ((∑ j, ‖LinearMap.toContinuousLinearMap ((bV.prod bW).coord j)‖) ^ k *
        ∑ q : Fin k → ι ⊕ κ,
          ‖lineDerivWord (((List.ofFn q).filterMap Sum.getLeft?).map bV)
            (fun e => lineDerivWord (((List.ofFn q).filterMap Sum.getRight?).map bW)
              (fun a => Θ (e, a)) c.2) c.1‖) := by
    intro k
    have hz : c + T 0 ∈ A := by rwa [map_zero, add_zero]
    have h := norm_iteratedFDeriv_comp_affine_le hA hΘ T c hz k
    rw [map_zero, add_zero] at h
    refine h.trans ?_
    rw [mul_comm]
    gcongr
    exact norm_iteratedFDeriv_prod_le_of_basis bV bW hA hΘ hc k
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun q =>
        Finset.single_le_sum (f := fun q : Fin k → ι ⊕ κ =>
          ‖lineDerivWord (((List.ofFn q).filterMap Sum.getLeft?).map bV)
            (fun e => lineDerivWord (((List.ofFn q).filterMap Sum.getRight?).map bW)
              (fun a => Θ (e, a)) c.2) c.1‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ q)
  refine h1.trans ?_
  rw [mul_comm (‖iteratedFDeriv ℝ n _ 0‖)]
  gcongr
  refine h2.trans (Finset.sum_le_sum fun i _ => ?_)
  gcongr
  exact h3 (n - i)

end Langlands.Analysis

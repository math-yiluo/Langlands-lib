import Langlands.Analysis.SeveralComplex.CartanCube.HolSheaf
import Langlands.Analysis.SeveralComplex.CartanCube.AnalyticCut
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Holomorphic functions on open subsets of a complex normed space

* `HolStructure.evalAlg`: evaluation of the functions of a `HolStructure` at a point, and the
  principle that matrices of such functions are determined by their values at all points.
* `stdHol E`: the `HolStructure` of holomorphic functions on the open subsets of a complex normed
  space `E`. A function `f` on an open set `U` belongs to it when its extension by zero is complex
  differentiable on `U`.
* `CousinPair.sections`, `CousinPair.matrices`, `SplitPair.sections`: the additive Cousin property
  and the splitting property of a pair of sets, restated for finite families and square matrices
  of sections of `stdHol E`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open TopologicalSpace Set

namespace HolStructure

variable {X : Type} [TopologicalSpace X] (𝒪 : HolStructure X)

/-- Evaluation of the functions of `𝒪` on `V` at a point of `V`. -/
def evalAlg {V : Opens X} (x : V) : 𝒪.sec V →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : V => ℂ) x).comp (𝒪.sec V).val

@[simp] lemma evalAlg_apply {V : Opens X} (x : V) (f : 𝒪.sec V) :
    𝒪.evalAlg x f = (f : V → ℂ) x := rfl

@[simp] lemma evalAlg_resAlg {U V : Opens X} (h : V ≤ U) (x : V) (f : 𝒪.sec U) :
    𝒪.evalAlg x (𝒪.resAlg h f) = 𝒪.evalAlg ⟨x.1, h x.2⟩ f := rfl

lemma ext_eval {V : Opens X} {f g : 𝒪.sec V} (h : ∀ x : V, 𝒪.evalAlg x f = 𝒪.evalAlg x g) :
    f = g :=
  Subtype.ext (funext h)

/-- A matrix of functions of `𝒪` is determined by its values at all points. -/
lemma matrix_ext_eval {V : Opens X} {m n : Type*} {M N : Matrix m n (𝒪.sec V)}
    (h : ∀ x : V, M.map (𝒪.evalAlg x) = N.map (𝒪.evalAlg x)) : M = N := by
  refine Matrix.ext fun i j => ?_
  exact 𝒪.ext_eval fun x => congrFun (congrFun (h x) i) j

@[simp] lemma map_resAlg_map_evalAlg {U V : Opens X} (h : V ≤ U) (x : V) {m n : Type*}
    (A : Matrix m n (𝒪.sec U)) :
    (A.map (𝒪.resAlg h)).map (𝒪.evalAlg x) = A.map (𝒪.evalAlg ⟨x.1, h x.2⟩) := rfl

end HolStructure

section Ext

variable {X : Type} [TopologicalSpace X]

open Classical in
/-- Extension by zero of a function on an open set. -/
def extFun (U : Opens X) (f : U → ℂ) : X → ℂ := fun z => if h : z ∈ U then f ⟨z, h⟩ else 0

lemma extFun_of_mem {U : Opens X} (f : U → ℂ) {z : X} (hz : z ∈ U) :
    extFun U f z = f ⟨z, hz⟩ := by
  simp [extFun, hz]

@[simp] lemma extFun_coe {U : Opens X} (f : U → ℂ) (x : U) : extFun U f x = f x :=
  extFun_of_mem f x.2

end Ext

section Std

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The functions on an open set `U` whose extension by zero is complex differentiable on `U`. -/
def stdHolSub (U : Opens E) : Subalgebra ℂ (U → ℂ) where
  carrier := {f | DifferentiableOn ℂ (extFun U f) U}
  mul_mem' {f g} hf hg := by
    have hf' : DifferentiableOn ℂ (extFun U f) U := hf
    have hg' : DifferentiableOn ℂ (extFun U g) U := hg
    show DifferentiableOn ℂ (extFun U (f * g)) U
    refine (hf'.mul hg').congr fun z hz => ?_
    simp [extFun_of_mem _ hz]
  add_mem' {f g} hf hg := by
    have hf' : DifferentiableOn ℂ (extFun U f) U := hf
    have hg' : DifferentiableOn ℂ (extFun U g) U := hg
    show DifferentiableOn ℂ (extFun U (f + g)) U
    refine (hf'.add hg').congr fun z hz => ?_
    simp [extFun_of_mem _ hz]
  algebraMap_mem' c := by
    show DifferentiableOn ℂ (extFun U (algebraMap ℂ (U → ℂ) c)) U
    refine (differentiableOn_const c).congr fun z hz => ?_
    simp [extFun_of_mem _ hz]

variable (E) in
/-- The holomorphic functions on the open subsets of a complex normed space. -/
def stdHol : HolStructure E where
  sec := stdHolSub
  res_mem {U V} h f hf := by
    have hf' : DifferentiableOn ℂ (extFun U f) U := hf
    show DifferentiableOn ℂ (extFun V (restrictFun h f)) V
    refine (hf'.mono h).congr fun z hz => ?_
    simp [extFun_of_mem _ hz, extFun_of_mem _ (h hz), restrictFun]
  mem_of_local {U} f hloc := by
    show DifferentiableOn ℂ (extFun U f) U
    intro z hz
    obtain ⟨V, hVU, hzV, hV⟩ := hloc ⟨z, hz⟩
    have hV' : DifferentiableOn ℂ (extFun V (restrictFun hVU f)) V := hV
    have hd : DifferentiableAt ℂ (extFun V (restrictFun hVU f)) z :=
      hV'.differentiableAt (V.isOpen.mem_nhds hzV)
    have heq : extFun U f =ᶠ[nhds z] extFun V (restrictFun hVU f) := by
      filter_upwards [V.isOpen.mem_nhds hzV] with w hw
      simp [extFun_of_mem _ hw, extFun_of_mem _ (hVU hw), restrictFun]
    exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

lemma stdHol_mem_iff {U : Opens E} (f : U → ℂ) :
    f ∈ (stdHol E).sec U ↔ DifferentiableOn ℂ (extFun U f) U := Iff.rfl

/-- The extension by zero of a holomorphic function on `U` is complex differentiable on `U`. -/
lemma differentiableOn_extFun {U : Opens E} (f : (stdHol E).sec U) :
    DifferentiableOn ℂ (extFun U f) U := f.2

lemma extFun_eq_evalAlg {U : Opens E} (f : (stdHol E).sec U) {z : E} (hz : z ∈ U) :
    extFun U f z = (stdHol E).evalAlg ⟨z, hz⟩ f := extFun_of_mem _ hz

/-- The restriction to `U` of a function complex differentiable on `U`. -/
def ofFun (U : Opens E) (g : E → ℂ) (hg : DifferentiableOn ℂ g U) : (stdHol E).sec U :=
  ⟨fun x => g x, hg.congr fun z hz => by simp [extFun_of_mem _ hz]⟩

@[simp] lemma ofFun_apply (U : Opens E) (g : E → ℂ) (hg : DifferentiableOn ℂ g U) (x : U) :
    (ofFun U g hg : U → ℂ) x = g x := rfl

@[simp] lemma evalAlg_ofFun (U : Opens E) (g : E → ℂ) (hg : DifferentiableOn ℂ g U) (x : U) :
    (stdHol E).evalAlg x (ofFun U g hg) = g x := rfl

/-! ### Finite families of sections -/

section Vec

/-- A finite family of holomorphic functions on `U` as one vector-valued function on `E`. -/
def vecFun {κ : Type} (U : Opens E) (f : κ → (stdHol E).sec U) : E → (κ → ℂ) :=
  fun z i => extFun U (f i) z

lemma differentiableOn_vecFun {κ : Type} [Fintype κ] (U : Opens E) (f : κ → (stdHol E).sec U) :
    DifferentiableOn ℂ (vecFun U f) U :=
  differentiableOn_pi.2 fun i => differentiableOn_extFun (f i)

/-- The components of a vector-valued function complex differentiable on `U`. -/
def vecOfFun {κ : Type} [Fintype κ] (U : Opens E) (g : E → (κ → ℂ)) (hg : DifferentiableOn ℂ g U) :
    κ → (stdHol E).sec U :=
  fun i => ofFun U (fun z => g z i) (differentiableOn_pi.1 hg i)

end Vec

/-! ### Square matrices of sections -/

section Mat

open scoped Matrix.Norms.Operator

/-- Matrices with the operator norm as a normed space are linearly homeomorphic to arrays. -/
def matCLE {n : Type} [Fintype n] : (n → n → ℂ) ≃L[ℂ] Matrix n n ℂ :=
  (Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv

/-- A square matrix of holomorphic functions on `U` as one matrix-valued function on `E`. -/
def matFun {n : Type} (U : Opens E) (A : Matrix n n ((stdHol E).sec U)) : E → Matrix n n ℂ :=
  fun z => Matrix.of fun i j => extFun U (A i j) z

lemma differentiableOn_matFun {n : Type} [Fintype n] (U : Opens E) (A : Matrix n n ((stdHol E).sec U)) :
    DifferentiableOn ℂ (matFun U A) U := by
  have h : DifferentiableOn ℂ (fun z (i j : n) => extFun U (A i j) z) U :=
    differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => differentiableOn_extFun (A i j)
  exact (matCLE (n := n)).comp_differentiableOn_iff.2 h

lemma matFun_eq_map {n : Type} (U : Opens E) (A : Matrix n n ((stdHol E).sec U)) {z : E} (hz : z ∈ U) :
    matFun U A z = A.map ((stdHol E).evalAlg ⟨z, hz⟩) := by
  ext i j
  exact extFun_of_mem _ hz

lemma differentiableOn_entry {n : Type} [Fintype n] {U : Opens E} {g : E → Matrix n n ℂ} (hg : DifferentiableOn ℂ g U)
    (i j : n) : DifferentiableOn ℂ (fun z => g z i j) U := by
  have h : DifferentiableOn ℂ (fun z => (matCLE (n := n)).symm (g z)) U :=
    (matCLE (n := n)).symm.comp_differentiableOn_iff.2 hg
  exact differentiableOn_pi.1 (differentiableOn_pi.1 h i) j

/-- The matrix of holomorphic functions given by a matrix-valued function complex differentiable
on `U`. -/
def matOfFun {n : Type} [Fintype n] (U : Opens E) (g : E → Matrix n n ℂ) (hg : DifferentiableOn ℂ g U) :
    Matrix n n ((stdHol E).sec U) :=
  Matrix.of fun i j => ofFun U (fun z => g z i j) (differentiableOn_entry hg i j)

@[simp] lemma map_evalAlg_matOfFun {n : Type} [Fintype n] (U : Opens E) (g : E → Matrix n n ℂ)
    (hg : DifferentiableOn ℂ g U) (x : U) :
    (matOfFun U g hg).map ((stdHol E).evalAlg x) = g x := by
  ext i j
  rfl

end Mat

/-! ### Section forms of the Cousin and splitting properties -/

/-- The additive Cousin property for finite families of holomorphic functions. -/
theorem CousinPair.sections {X' X'' : Set E} (h : CousinPair X' X'') {κ : Type} [Fintype κ]
    (W : Opens E) (hS : X' ∩ X'' ⊆ W) (f : κ → (stdHol E).sec W) :
    ∃ (U' U'' : Opens E) (hU : U' ⊓ U'' ≤ W), X' ⊆ U' ∧ X'' ⊆ U'' ∧
      ∃ (f' : κ → (stdHol E).sec U') (f'' : κ → (stdHol E).sec U''), ∀ i,
        (stdHol E).resAlg hU (f i) =
          (stdHol E).resAlg inf_le_left (f' i) - (stdHol E).resAlg inf_le_right (f'' i) := by
  obtain ⟨U', U'', hU', hU'', hX', hX'', hUW, g', g'', hg', hg'', heq⟩ :=
    h (κ → ℂ) W W.isOpen hS (vecFun W f) (differentiableOn_vecFun W f)
  refine ⟨⟨U', hU'⟩, ⟨U'', hU''⟩, fun z hz => hUW hz, hX', hX'',
    vecOfFun ⟨U', hU'⟩ g' hg', vecOfFun ⟨U'', hU''⟩ g'' hg'', fun i => ?_⟩
  refine (stdHol E).ext_eval fun x => ?_
  have hx : x.1 ∈ U' ∩ U'' := x.2
  have := congrFun (heq x.1 hx) i
  simp only [vecFun, Pi.sub_apply] at this
  simp only [map_sub, HolStructure.evalAlg_resAlg]
  rw [← extFun_eq_evalAlg]
  exact this

/-- The additive Cousin property for square matrices of holomorphic functions. -/
theorem CousinPair.matrices {X' X'' : Set E} (h : CousinPair X' X'') {n : Type} [Fintype n]
    (W : Opens E) (hS : X' ∩ X'' ⊆ W) (A : Matrix n n ((stdHol E).sec W)) :
    ∃ (U' U'' : Opens E) (hU : U' ⊓ U'' ≤ W), X' ⊆ U' ∧ X'' ⊆ U'' ∧
      ∃ (A' : Matrix n n ((stdHol E).sec U')) (A'' : Matrix n n ((stdHol E).sec U'')),
        A.map ((stdHol E).resAlg hU) =
          A'.map ((stdHol E).resAlg inf_le_left) - A''.map ((stdHol E).resAlg inf_le_right) := by
  obtain ⟨U', U'', hU, hX', hX'', f', f'', heq⟩ :=
    h.sections W hS (fun p : n × n => A p.1 p.2)
  refine ⟨U', U'', hU, hX', hX'', Matrix.of fun i j => f' (i, j),
    Matrix.of fun i j => f'' (i, j), ?_⟩
  exact Matrix.ext fun i j => heq (i, j)

section SplitSections

open scoped Matrix.Norms.Operator

/-- The splitting property for square matrices of holomorphic functions. -/
theorem SplitPair.sections {X' X'' : Set E} (h : SplitPair X' X'') {n : Type} [Fintype n]
    [DecidableEq n] [Nonempty n] (W : Opens E) (hS : X' ∩ X'' ⊆ W)
    (A B : Matrix n n ((stdHol E).sec W)) :
    ∃ (U' U'' : Opens E) (hU : U' ⊓ U'' ≤ W), X' ⊆ U' ∧ X'' ⊆ U'' ∧
      ∃ (B' E'' E''i : Matrix n n ((stdHol E).sec U''))
        (E' E'i : Matrix n n ((stdHol E).sec U')),
        E' * E'i = 1 ∧ E'i * E' = 1 ∧ E'' * E''i = 1 ∧ E''i * E'' = 1 ∧
        1 + ((stdHol E).resAlg hU).mapMatrix A *
            (((stdHol E).resAlg inf_le_right).mapMatrix B' - ((stdHol E).resAlg hU).mapMatrix B) =
          ((stdHol E).resAlg inf_le_left).mapMatrix E' *
            ((stdHol E).resAlg inf_le_right).mapMatrix E'' := by
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℂ _
  obtain ⟨U', U'', hU', hU'', hX', hX'', hUW, B', F', F'', hB', hF', hF'', hu', hu'', heq⟩ :=
    h (Matrix n n ℂ) W W.isOpen hS (matFun W A) (matFun W B) (differentiableOn_matFun W A)
      (differentiableOn_matFun W B)
  have hF'i : DifferentiableOn ℂ (fun z => Ring.inverse (F' z)) U' := hF'.inverse hu'
  have hF''i : DifferentiableOn ℂ (fun z => Ring.inverse (F'' z)) U'' := hF''.inverse hu''
  set O' : Opens E := ⟨U', hU'⟩
  set O'' : Opens E := ⟨U'', hU''⟩
  refine ⟨O', O'', fun z hz => hUW hz, hX', hX'', matOfFun O'' B' hB', matOfFun O'' F'' hF'',
    matOfFun O'' _ hF''i, matOfFun O' F' hF', matOfFun O' _ hF'i, ?_, ?_, ?_, ?_, ?_⟩
  · refine (stdHol E).matrix_ext_eval fun x => ?_
    change ((stdHol E).evalAlg x).mapMatrix _ = ((stdHol E).evalAlg x).mapMatrix _
    rw [map_mul, map_one]
    simp only [AlgHom.mapMatrix_apply, map_evalAlg_matOfFun]
    exact Ring.mul_inverse_cancel _ (hu' x x.2)
  · refine (stdHol E).matrix_ext_eval fun x => ?_
    change ((stdHol E).evalAlg x).mapMatrix _ = ((stdHol E).evalAlg x).mapMatrix _
    rw [map_mul, map_one]
    simp only [AlgHom.mapMatrix_apply, map_evalAlg_matOfFun]
    exact Ring.inverse_mul_cancel _ (hu' x x.2)
  · refine (stdHol E).matrix_ext_eval fun x => ?_
    change ((stdHol E).evalAlg x).mapMatrix _ = ((stdHol E).evalAlg x).mapMatrix _
    rw [map_mul, map_one]
    simp only [AlgHom.mapMatrix_apply, map_evalAlg_matOfFun]
    exact Ring.mul_inverse_cancel _ (hu'' x x.2)
  · refine (stdHol E).matrix_ext_eval fun x => ?_
    change ((stdHol E).evalAlg x).mapMatrix _ = ((stdHol E).evalAlg x).mapMatrix _
    rw [map_mul, map_one]
    simp only [AlgHom.mapMatrix_apply, map_evalAlg_matOfFun]
    exact Ring.inverse_mul_cancel _ (hu'' x x.2)
  · refine (stdHol E).matrix_ext_eval fun x => ?_
    change ((stdHol E).evalAlg x).mapMatrix _ = ((stdHol E).evalAlg x).mapMatrix _
    have hx : x.1 ∈ U' ∩ U'' := x.2
    have hxW : x.1 ∈ W := hUW hx
    simp only [map_mul, map_add, map_one, map_sub, AlgHom.mapMatrix_apply]
    simp only [HolStructure.map_resAlg_map_evalAlg]
    rw [← matFun_eq_map W A hxW, ← matFun_eq_map W B hxW]
    exact heq x.1 hx

end SplitSections

end Std

end Langlands.Analysis.SeveralComplex.CartanCube

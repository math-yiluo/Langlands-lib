import Langlands.Analysis.SeveralComplex.CartanCube.Tuples

/-! # Generators and syzygy-type statements near a set

For a sheaf of modules `F` over a sheaf of function algebras and a set `K`:

* `InSpan F ν s K`: the section `s` is, over an open neighbourhood of `K`, a combination of the
  sections `ν` with holomorphic coefficients;
* `HasGens F K` (Cartan's Theorem A' near `K`): finitely many sections over an open
  neighbourhood of `K` generate `F` at every point of that neighbourhood;
* `HasSyz F K` (Cartan's Theorem B near `K`, in its degree-one form): for every family `ν`
  generating `F` over an open neighbourhood `U` of `K`, every section over `U` lies in the span
  of `ν` over some open neighbourhood of `K`.

`HasSyz.inSpan` and `HasSyz.tuple` extend `HasSyz` to generating families indexed by an arbitrary
finite type and to finitely many sections at once. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open TopologicalSpace

variable {X : Type} [TopologicalSpace X] {𝒪 : HolStructure X}

/-- The section `s` is a combination of the sections `ν` over an open neighbourhood of `K`. -/
def InSpan (F : CSheaf 𝒪) {U : Opens X} {ι : Type} [Fintype ι] (ν : ι → F.M U) (s : F.M U)
    (K : Set X) : Prop :=
  ∃ (W : Opens X) (hW : W ≤ U), K ⊆ W ∧ ∃ a : ι → 𝒪.sec W, F.res hW s = ∑ i, a i • F.res hW (ν i)

/-- Finitely many sections over an open neighbourhood of `K` generate `F` there. -/
def HasGens (F : CSheaf 𝒪) (K : Set X) : Prop :=
  ∃ U : Opens X, K ⊆ U ∧ ∃ m, ∃ ν : Fin m → F.M U, Generates F ν

/-- For generators `ν` of `F` over an open neighbourhood of `K`, every section over that
neighbourhood is a combination of `ν` over a smaller open neighbourhood of `K`. -/
def HasSyz (F : CSheaf 𝒪) (K : Set X) : Prop :=
  ∀ (U : Opens X), K ⊆ U → ∀ (m : ℕ) (ν : Fin m → F.M U), Generates F ν → ∀ s : F.M U,
    InSpan F ν s K

variable {F : CSheaf 𝒪}

lemma Generates.resT {U U' : Opens X} {ι : Type} [Fintype ι] {ν : ι → F.M U}
    (hν : Generates F ν) (h : U' ≤ U) : Generates F (F.resT h ν) :=
  hν.res h

lemma HasGens.mono {K K' : Set X} (h : HasGens F K) (hK : K' ⊆ K) : HasGens F K' := by
  obtain ⟨U, hKU, m, ν, hν⟩ := h
  exact ⟨U, hK.trans hKU, m, ν, hν⟩

lemma InSpan.mono {U : Opens X} {ι : Type} [Fintype ι] {ν : ι → F.M U} {s : F.M U}
    {K K' : Set X} (h : InSpan F ν s K) (hK : K' ⊆ K) : InSpan F ν s K' := by
  obtain ⟨W, hW, hKW, a, ha⟩ := h
  exact ⟨W, hW, hK.trans hKW, a, ha⟩

/-- `HasSyz` for generating families indexed by an arbitrary finite type. -/
lemma HasSyz.inSpan {K : Set X} (h : HasSyz F K) {U : Opens X} (hK : K ⊆ U) {ι : Type}
    [Fintype ι] {ν : ι → F.M U} (hν : Generates F ν) (s : F.M U) : InSpan F ν s K := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨W, hW, hKW, a, ha⟩ := h U hK _ (ν ∘ e.symm) (hν.comp_equiv e.symm) s
  refine ⟨W, hW, hKW, a ∘ e, ?_⟩
  rw [ha]
  have := Equiv.sum_comp e (fun k => a k • F.res hW ((ν ∘ e.symm) k))
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
  exact this.symm

/-- `HasSyz` for finitely many sections at once. -/
lemma HasSyz.tuple {K : Set X} (h : HasSyz F K) {U : Opens X} (hK : K ⊆ U) {ι : Type}
    [Fintype ι] {ν : ι → F.M U} (hν : Generates F ν) {κ : Type} [Finite κ] (t : κ → F.M U) :
    ∃ (W : Opens X) (hW : W ≤ U), K ⊆ W ∧ ∃ A : Matrix ι κ (𝒪.sec W),
      F.resT hW t = F.tupMul (F.resT hW ν) A := by
  have := fun k => h.inSpan hK hν (t k)
  choose W hW hKW a ha using this
  obtain ⟨W₀, hKW₀, hW₀⟩ := exists_opens_le_of_finite W hKW
  refine ⟨W₀ ⊓ U, inf_le_right, fun x hx => ⟨hKW₀ hx, hK hx⟩,
    fun i k => 𝒪.resAlg (inf_le_left.trans (hW₀ k)) (a k i), ?_⟩
  funext k
  have := congrArg (F.res (inf_le_left.trans (hW₀ k) : W₀ ⊓ U ≤ W k)) (ha k)
  rw [F.res_res, map_sum] at this
  simp only [F.res_smul, F.res_res] at this
  simpa [CSheaf.tupMul, CSheaf.resT] using this

end Langlands.Analysis.SeveralComplex.CartanCube

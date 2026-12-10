import Langlands.RingTheory.TwistedHattoriStallingsTrace.ChangeOfFamily
import Mathlib.Algebra.Module.ULift

/-!
# The twisted trace and extension of scalars

Let `u : B →+* B'` be a homomorphism of rings (unital, not necessarily commutative) and
`ι : P → Q` a `u`-semilinear map exhibiting the left `B'`-module `Q` as the extension of
scalars `B' ⊗_B P` (`Langlands.IsExtensionOfScalars u ι`). This file proves:

* a linear form `f` on `P` extends to a linear form `f'` on `Q` with `f' (ι x) = u (f x)`
  (`Langlands.IsExtensionOfScalars.exists_form`), and `B'`-linear endomorphisms of `Q` that agree
  on `ι(P)` are equal (`Langlands.IsExtensionOfScalars.linearMap_ext`);
* a finite dual family `(x_i, f_i)` of `P` gives the dual family `(ι x_i, f'_i)` of `Q`
  (`Langlands.IsExtensionOfScalars.exists_dualFamily`), so `Q` is finitely generated projective
  when `P` is (`Langlands.IsExtensionOfScalars.finite_projective`);
* for ring endomorphisms `θ`, `θ'` with `u ∘ θ = θ' ∘ u`, a `θ`-semilinear endomorphism `φ` of a
  finitely generated projective `P` has exactly one `θ'`-semilinear endomorphism `φ'` of `Q`
  with `φ' ∘ ι = ι ∘ φ` (`Langlands.IsExtensionOfScalars.existsUnique_semilinear`), and
  `tr_θ'(φ')` is the image of `tr_θ(φ)` under `B_θ → B'_θ'`
  (`Langlands.twistedTrace_eq_map_of_isExtensionOfScalars`).
-/

namespace Langlands

universe u v w u' w'

section ExtensionOfScalars

variable {B : Type u} [Ring B] {P : Type v} [AddCommGroup P] [Module B P]
  {B' : Type u'} [Ring B'] {Q : Type w'} [AddCommGroup Q] [Module B' Q]
  {u : B →+* B'} {ι : P →ₛₗ[u] Q}

/-- Along an extension of scalars `ι : P → Q`, a `B`-linear form `f` on `P` extends to a
`B'`-linear form `f'` on `Q` with `f' (ι x) = u (f x)`: apply the universal property to the
`u`-semilinear map `u ∘ f` into a copy of `B'`. -/
theorem IsExtensionOfScalars.exists_form (hι : IsExtensionOfScalars u ι) (f : P →ₗ[B] B) :
    ∃ f' : Q →ₗ[B'] B', ∀ x : P, f' (ι x) = u (f x) := by
  let h : P →ₛₗ[u] ULift.{w'} B' :=
    { toFun := fun x => ULift.up (u (f x))
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  obtain ⟨g, hg, -⟩ := hι (ULift.{w'} B') h
  refine ⟨(ULift.moduleEquiv : ULift.{w'} B' ≃ₗ[B'] B').toLinearMap.comp g, fun x => ?_⟩
  change (g (ι x)).down = u (f x)
  rw [hg x]
  rfl

/-- Two `B'`-linear endomorphisms of an extension of scalars `Q` that agree on the image of `ι`
are equal: the uniqueness in the universal property, for the test module a copy of `Q`. -/
theorem IsExtensionOfScalars.linearMap_ext (hι : IsExtensionOfScalars u ι) {g₁ g₂ : Q →ₗ[B'] Q}
    (h : ∀ x : P, g₁ (ι x) = g₂ (ι x)) : g₁ = g₂ := by
  let e : ULift.{u'} Q ≃ₗ[B'] Q := ULift.moduleEquiv
  let k : P →ₛₗ[u] ULift.{u'} Q := e.symm.toLinearMap.comp (g₂.comp ι)
  have key := (hι (ULift.{u'} Q) k).unique (y₁ := e.symm.toLinearMap.comp g₁)
    (y₂ := e.symm.toLinearMap.comp g₂) (fun x => by simp [k, h x]) (fun x => by simp [k])
  ext q
  simpa using congrArg (fun g : Q →ₗ[B'] ULift.{u'} Q => e (g q)) key

/-- Along an extension of scalars `ι : P → Q`, a finite dual family `(x_i, f_i)` of `P` gives
the dual family `(ι x_i, f'_i)` of `Q`, where `f'_i` is the extension of `f_i` with
`f'_i (ι x) = u (f_i x)`. -/
theorem IsExtensionOfScalars.exists_dualFamily (hι : IsExtensionOfScalars u ι)
    {I : Type w} [Fintype I] {x : I → P} {f : I → (P →ₗ[B] B)}
    (hx : ∀ y : P, ∑ i, f i y • x i = y) :
    ∃ f' : I → (Q →ₗ[B'] B'), (∀ i y, f' i (ι y) = u (f i y)) ∧
      ∀ q : Q, ∑ i, f' i q • ι (x i) = q := by
  choose f' hf' using fun i => hι.exists_form (f i)
  refine ⟨f', hf', fun q => ?_⟩
  have key : (∑ i, (f' i).smulRight (ι (x i))) = LinearMap.id :=
    hι.linearMap_ext fun y => by
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, hf', LinearMap.id_apply]
      simp_rw [← LinearMap.map_smulₛₗ, ← map_sum, hx y]
  simpa using congrArg (fun g : Q →ₗ[B'] Q => g q) key

end ExtensionOfScalars

section BaseChange

variable {B : Type u} [Ring B] {P : Type v} [AddCommGroup P] [Module B P]
  {B' : Type u'} [Ring B'] {Q : Type w'} [AddCommGroup Q] [Module B' Q]
  {u : B →+* B'} {ι : P →ₛₗ[u] Q}

/-- Along an extension of scalars, a finitely generated projective module gives a finitely
generated projective module. -/
theorem IsExtensionOfScalars.finite_projective (hι : IsExtensionOfScalars u ι)
    [Module.Finite B P] [Module.Projective B P] :
    Module.Finite B' Q ∧ Module.Projective B' Q := by
  obtain ⟨f', -, hf'⟩ := hι.exists_dualFamily (FiniteDualFamily.choose B P).sum_coord_smul
  exact ⟨finite_of_dualFamily hf', projective_of_dualFamily hf'⟩

variable {θ : B →+* B} {θ' : B' →+* B'}

/-- If `(ι x_i, f'_i)` is a dual family of `Q` and `φ' ∘ ι = ι ∘ φ`, then
`φ' q = Σ_i θ'(f'_i(q)) • ι(φ(x_i))`. -/
theorem semilinear_apply_eq_sum_of_dualFamily {I : Type w} [Fintype I] {x : I → P}
    {f' : I → (Q →ₗ[B'] B')} (hf' : ∀ q : Q, ∑ i, f' i q • ι (x i) = q) (φ : P →ₛₗ[θ] P)
    (φ' : Q →ₛₗ[θ'] Q) (hφ' : ∀ y : P, φ' (ι y) = ι (φ y)) (q : Q) :
    φ' q = ∑ i, θ' (f' i q) • ι (φ (x i)) := by
  conv_lhs => rw [← hf' q]
  simp only [map_sum, LinearMap.map_smulₛₗ, hφ']

/-- Base change of a semilinear endomorphism: for `u ∘ θ = θ' ∘ u`, a `θ`-semilinear
endomorphism `φ` of `P` has exactly one `θ'`-semilinear endomorphism `φ'` of `Q` with
`φ' (ι x) = ι (φ x)`, namely `q ↦ Σ_i θ'(f'_i(q)) • ι(φ(x_i))` for a dual family `(x_i, f_i)` of
`P`. -/
theorem IsExtensionOfScalars.existsUnique_semilinear (hι : IsExtensionOfScalars u ι)
    [Module.Finite B P] [Module.Projective B P] (hu : ∀ b : B, u (θ b) = θ' (u b))
    (φ : P →ₛₗ[θ] P) : ∃! φ' : Q →ₛₗ[θ'] Q, ∀ x : P, φ' (ι x) = ι (φ x) := by
  set F := FiniteDualFamily.choose B P
  obtain ⟨f', hf'ι, hf'⟩ := hι.exists_dualFamily F.sum_coord_smul
  let φ' : Q →ₛₗ[θ'] Q :=
    { toFun := fun q => ∑ i, θ' (f' i q) • ι (φ (F.vec i))
      map_add' := fun q₁ q₂ => by simp only [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c q => by
        simp only [map_smul, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum] }
  refine ⟨φ', fun y => ?_, fun ψ hψ => ?_⟩
  · change ∑ i, θ' (f' i (ι y)) • ι (φ (F.vec i)) = ι (φ y)
    simp only [hf'ι, ← hu, ← LinearMap.map_smulₛₗ, ← map_sum]
    rw [F.sum_coord_smul y]
  · ext q
    exact semilinear_apply_eq_sum_of_dualFamily hf' φ ψ hψ q

/-- Naturality of the twisted trace under extension of scalars: if `φ' ∘ ι = ι ∘ φ`, then
`tr_θ'(φ')` is the image of `tr_θ(φ)` under the map `B_θ → B'_θ'` induced by `u`. -/
theorem twistedTrace_eq_map_of_isExtensionOfScalars (hι : IsExtensionOfScalars u ι)
    [Module.Finite B P] [Module.Projective B P] [Module.Finite B' Q] [Module.Projective B' Q]
    (hu : ∀ b : B, u (θ b) = θ' (u b)) (φ : P →ₛₗ[θ] P) (φ' : Q →ₛₗ[θ'] Q)
    (hφ' : ∀ x : P, φ' (ι x) = ι (φ x)) :
    twistedTrace φ' = TwistedCocentre.map θ (u : B →ₙ+* B') hu (twistedTrace φ) := by
  set F := FiniteDualFamily.choose B P
  obtain ⟨f', hf'ι, hf'⟩ := hι.exists_dualFamily F.sum_coord_smul
  rw [← twistedTraceOfFamily_eq_twistedTrace hf' φ', twistedTrace_def]
  change TwistedCocentre.mk θ' (∑ i, f' i (φ' (ι (F.vec i)))) =
    TwistedCocentre.mk θ' (u (∑ i, F.coord i (φ (F.vec i))))
  simp only [hφ', hf'ι, map_sum]

end BaseChange

end Langlands

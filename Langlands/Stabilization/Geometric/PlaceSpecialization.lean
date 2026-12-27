import Langlands.Stabilization.Geometric.LocalStableGermExpansion
import Langlands.Stabilization.Geometric.ParabolicSplitting
import Langlands.Endoscopy.Weighted.OrbitalGermProof

/-! # Specializing a regular splitting identity one place at a time -/

noncomputable section
set_option autoImplicit false
open Filter Topology Langlands.GMFamily
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Classical

universe u v l e

namespace Langlands.Stabilization.Geometric

/-- The functions of one variable on which regular restriction determines
evaluation at a specified local argument. -/
structure PlaceSpecialization (X : Type*) where
  point : X
  regular : Set X
  domain : Submodule ℂ (X → ℂ)
  detect : ∀ f ∈ domain, (∀ x ∈ regular, f x = 0) → f point = 0

namespace PlaceSpecialization

variable {Y : Type*}

/-- Keep this place fixed in the initial identity. -/
def fixed (y : Y) : PlaceSpecialization Y where
  point := y
  regular := {y}
  domain := ⊤
  detect _ _ h := h y rfl

/-- A place at which the singular values are actual limits along a
regular deformation. -/
def ofLimit (y : Y) (L : Filter Y) [L.NeBot] (U : Set Y) (hU : U ∈ L) :
    PlaceSpecialization Y where
  point := y
  regular := U
  domain :=
    { carrier := {f | Tendsto f L (𝓝 (f y))}
      zero_mem' := tendsto_const_nhds
      add_mem' := by
        intro f g hf hg
        exact Tendsto.add hf hg
      smul_mem' := by
        intro c f hf
        exact Tendsto.const_smul hf c }
  detect f hf h := tendsto_nhds_unique hf
    (tendsto_const_nhds.congr' ((show ∀ᶠ x in L, x ∈ U from hU).mono fun x hx => (h x hx).symm))

section Germ

variable {A : Tests.{u,v}} {L : Filter A.Index} {g : Dist A →ₗ[ℂ] Dist A}
  (hg : IsGerm A L g) (V : Set A.Index) (r : A.Index → Y) (y : Y) (τ : geometricAt A L)

/-- A regular expansion through a local dual, with its coefficient at the
singular argument. Different functions can have different neighborhoods. -/
def germSpace : Submodule ℂ (Y → ℂ) where
  carrier := {f | ∃ d : Module.Dual ℂ (geometricAt A L), f y = d τ ∧
    ∀ᶠ z in L, z ∈ V → f (r z) = d (germAt hg z)}
  zero_mem' := ⟨0, rfl, Eventually.of_forall fun _ _ => rfl⟩
  add_mem' := by
    rintro f h ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
    exact ⟨a + b, congrArg₂ (· + ·) ha hb, (ha'.and hb').mono fun _ hz hv =>
      congrArg₂ (· + ·) (hz.1 hv) (hz.2 hv)⟩
  smul_mem' := by
    rintro c f ⟨a, ha, ha'⟩
    exact ⟨c • a, congrArg (c • ·) ha, ha'.mono fun _ hz hv => congrArg (c • ·) (hz hv)⟩

/-- Specialization by the ordinary or stable Shalika expansion on a detecting locus. -/
def ofGerm [FiniteDimensional ℂ (LocalTests A L)] (hV : Detects A L V) :
    PlaceSpecialization Y where
  point := y
  regular := r '' V
  domain := germSpace hg V r y τ
  detect := by
    rintro f ⟨d, h, hd⟩ hf
    rw [h]
    let P := g.codRestrict (geometricAt A L) (fun t => hg.1 ⟨t, rfl⟩)
    let U := {z | z ∈ V → f (r z) = d (germAt hg z)}
    have hker : regularSpan A (U ∩ V) ≤ LinearMap.ker (d.comp P) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩
      exact (hu hv).symm.trans (hf _ ⟨z, hv, rfl⟩)
    obtain ⟨δ, hδ, eδ⟩ := (regularLift A L).2 g hg V hV U hd τ τ.property
    have he : P δ = τ := Subtype.ext eδ
    rw [← he]
    exact hker hδ

theorem ordinary_mem (f : A.Q) (q : Y → ℂ) (hq : q y = τ.val f)
    (hr : ∀ᶠ z in L, z ∈ V → q (r z) = A.eval z f) :
    q ∈ germSpace hg V r y τ :=
  ⟨(Module.Dual.eval ℂ A.Q f).comp (geometricAt A L).subtype, hq,
    (hr.and (hg.2 f)).mono fun _ h hv => (h.1 hv).trans h.2.symm⟩

theorem difference_mem (q : Y → ℂ) (d : WeightedGermData.{u,v,l,e} hg (q ∘ r))
    (hq : q y = d.IE τ d.test - d.I τ d.test) :
    q ∈ germSpace hg V r y τ :=
  ⟨d.singular, hq.trans (d.singular_apply τ).symm,
    d.eventuallyEq.mono fun _ h _ => h⟩

theorem stable_mem (q : Y → ℂ) (d : StableWeightedGermData.{u,v,l,e} hg (q ∘ r))
    (hq : q y = d.S τ d.test) : q ∈ germSpace hg V r y τ :=
  ⟨d.singular, hq.trans (d.singular_apply τ).symm,
    d.eventuallyEq.mono fun _ h _ => h⟩

end Germ

variable {ι : Type*} [Fintype ι] {X : ι → Type*} (D : ∀ i, PlaceSpecialization (X i))

/-- Only slices with the remaining arguments either regular or already
specialized are used. -/
def Separate (F : (∀ i, X i) → ℂ) : Prop :=
  ∀ (x : ∀ i, X i) (i : ι), (∀ j, j ≠ i → x j ∈ (D j).regular ∨ x j = (D j).point) →
    (fun y => F (Function.update x i y)) ∈ (D i).domain

theorem specialize {F H : (∀ i, X i) → ℂ} (hF : Separate D F) (hH : Separate D H)
    (h : ∀ x, (∀ i, x i ∈ (D i).regular) → F x = H x) :
    F (fun i => (D i).point) = H (fun i => (D i).point) := by
  suffices hs : ∀ (s : Finset ι) (x : ∀ i, X i),
      (∀ i ∈ s, x i = (D i).point) → (∀ i ∉ s, x i ∈ (D i).regular) → F x = H x from
    hs Finset.univ _ (fun _ _ => rfl) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun x _ hx => h x fun i => hx i (by simp)
  | @insert i s hi ih =>
    intro x hp hr
    have hm (j) (hj : j ≠ i) : x j ∈ (D j).regular ∨ x j = (D j).point := by
      by_cases hj' : j ∈ s
      · exact .inr (hp _ (Finset.mem_insert_of_mem hj'))
      · exact .inl (hr _ (by simp [hj, hj']))
    have hz := (D i).detect _ ((D i).domain.sub_mem (hF x i hm) (hH x i hm))
    have hu : Function.update x i (D i).point = x := by
      rw [← hp i (Finset.mem_insert_self _ _), Function.update_eq_self]
    apply sub_eq_zero.mp
    rw [← hu]
    apply hz
    intro y hy
    apply sub_eq_zero.mpr
    apply ih
    · intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      rw [Function.update_of_ne hji]
      exact hp _ (Finset.mem_insert_of_mem hj)
    · intro j hj
      by_cases e : j = i
      · subst j
        simpa using hy
      rw [Function.update_of_ne e]
      exact hr j (by simp [e, hj])

variable (W O : ∀ i, X i → ℂ)

/-- At the distinguished place take the weighted factor, elsewhere the
ordinary factor. -/
def factors (x : ∀ i, X i) : PlaceFactors ι :=
  ⟨fun i => W i (x i), fun i => O i (x i)⟩

theorem separate_sum (hw : ∀ i, W i ∈ (D i).domain) (ho : ∀ i, O i ∈ (D i).domain) :
    Separate D (fun x => ∑ j, (factors W O x).term j) := by
  let B (j i : ι) := if i = j then W i else O i
  have he (z : ∀ i, X i) (j : ι) :
      (factors W O z).term j = ∏ k, B j k (z k) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    unfold PlaceFactors.term factors
    simp only [B, ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
  intro x i _
  simp_rw [he]
  have es : (fun y => ∑ j, ∏ k, B j k (Function.update x i y k)) =
      ∑ j, (fun y => ∏ k, B j k (Function.update x i y k)) := by
    funext y
    rw [Finset.sum_apply]
  rw [es]
  apply Submodule.sum_mem
  intro j _
  have hb : B j i ∈ (D i).domain := by
    unfold B
    split
    · exact hw i
    · exact ho i
  convert (D i).domain.smul_mem (∏ k ∈ Finset.univ.erase i, B j k (x k)) hb using 1
  funext y
  rw [Pi.smul_apply, smul_eq_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}
  (hR : IsRootSet R) (ha : IsLeviSpace R a) (hp : a ≠ centralSpace R)
  (hw : ∀ i, W i ∈ (D i).domain) (ho : ∀ i, O i ∈ (D i).domain)

include hR ha hp hw ho in
/-- Binary splitting and lower comparison are needed only at regular tuples.
Only the difference of the global weighted terms needs to specialize. -/
theorem difference (o : ι) (I J : (∀ i, X i) → ℂ)
    (h : Separate D (fun x => J x - I x))
    (reg : ∀ x, (∀ i, x i ∈ (D i).regular) →
      (factors W O x).DifferenceInput o R a (I x) (J x)) :
    J (fun i => (D i).point) - I (fun i => (D i).point) =
      ∑ j, (factors W O (fun i => (D i).point)).term j :=
  specialize D h (separate_sum D W O hw ho) fun x hx => (reg x hx).expand hR ha hp

include hR ha hp hw ho in
/-- Specialization of the stable formula, for either the principal
term or an auxiliary datum. -/
theorem stable (o u : ι) (principal : Prop) (S : (∀ i, X i) → ℂ) (h : Separate D S)
    (reg : ∀ x, (∀ i, x i ∈ (D i).regular) →
      (factors W O x).StableInput o R a u principal (S x)) :
    S (fun i => (D i).point) = ∑ j, (factors W O (fun i => (D i).point)).term j :=
  specialize D h (separate_sum D W O hw ho) fun x hx => (reg x hx).expand hR ha hp

end PlaceSpecialization
end Langlands.Stabilization.Geometric

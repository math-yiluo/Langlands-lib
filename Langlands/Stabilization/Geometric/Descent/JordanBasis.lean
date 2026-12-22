import Langlands.Stabilization.Geometric.Descent.GermTransport

/-! # Completeness of a Jordan-normalized family -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

section

variable {I : Type u} {X : Type v} {Y : Type w} {L : Type r}
    (o : X → Y) (r : X → L) (B : I → L) (hinj : Function.Injective B)
    (he : ∀ a b, o a = o b ↔ r a = r b) (hr : Set.range r = Set.range B)

/-- Identify orbit sets with labels via the forms they represent. -/
def orbitLabelEquiv : ↥(Set.range o) ≃ I := by
  have h (s : ↥(Set.range o)) : ∃ i, B i = r s.property.choose := by
    show r s.property.choose ∈ Set.range B
    rw [← hr]
    exact Set.mem_range_self _
  let f (s : ↥(Set.range o)) := (h s).choose
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro s t hst
    have heq : r s.property.choose = r t.property.choose :=
      (h s).choose_spec.symm.trans ((congrArg B hst).trans (h t).choose_spec)
    exact Subtype.ext (s.property.choose_spec.symm.trans (((he _ _).mpr heq).trans
      t.property.choose_spec))
  · intro i
    obtain ⟨a, ha⟩ := show B i ∈ Set.range r by rw [hr]; exact Set.mem_range_self _
    let s : ↥(Set.range o) := ⟨o a, Set.mem_range_self _⟩
    exact ⟨s, hinj ((h s).choose_spec.trans (((he _ a).mp s.property.choose_spec).trans ha))⟩

theorem orbitLabelEquiv_apply (a : X) :
    B (orbitLabelEquiv o r B hinj he hr ⟨o a, Set.mem_range_self _⟩) = r a := by
  let s : ↥(Set.range o) := ⟨o a, Set.mem_range_self _⟩
  have h : ∃ i, B i = r s.property.choose := by
    show r s.property.choose ∈ Set.range B
    rw [← hr]
    exact Set.mem_range_self _
  exact h.choose_spec.trans ((he _ a).mp s.property.choose_spec)

end

namespace JordanSlice.GermTransport

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {U : GeometricTests ζ S}
    {d : LocalDescendant q x k} {J : JordanSlice d χ ζ}
    {A : DistributionBasis χ S T} {D : DistributionBasis ζ S U} {kind : OrbitalKind}
    (P : J.GermTransport A D kind)

/-- The set of distinct transported coordinate forms. -/
def transported : Set (T.space →ₗ[ℂ] ℂ) :=
  Set.range fun E : ↥(coordinates D kind k) => P.transport E.property

/-- Normalization by the transported vectors and descent of the whole ambient
family into the linear span of unipotent distributions. -/
structure BasisOn {I : Type v} (B : I → T.space →ₗ[ℂ] ℂ) : Prop where
  normalized : P.transported ⊆ Set.range B
  unipotent : ∀ i, ∃ E ∈ Submodule.span ℂ (coordinates D kind k),
    AgreesOn (fun f v => J.ambientGerm A kind f = J.descendantGerm D kind v) (B i) E

theorem span_transport (E : U.space →ₗ[ℂ] ℂ) (hE : E ∈ Submodule.span ℂ (coordinates D kind k)) :
    ∃ B ∈ Submodule.span ℂ P.transported,
      AgreesOn (fun f v => J.ambientGerm A kind f = J.descendantGerm D kind v) B E := by
  induction hE using Submodule.span_induction with
  | mem E hE =>
    exact ⟨P.transport hE, Submodule.subset_span ⟨⟨E, hE⟩, rfl⟩, fun _ _ => P.transport_eval hE⟩
  | zero => exact ⟨0, Submodule.zero_mem _, fun _ _ _ => rfl⟩
  | add E E' _ _ h h' =>
    obtain ⟨B, hb, ha⟩ := h
    obtain ⟨B', hb', ha'⟩ := h'
    exact ⟨B + B', Submodule.add_mem _ hb hb', fun f v he =>
      congrArg₂ (· + ·) (ha f v he) (ha' f v he)⟩
  | smul c E _ h =>
    obtain ⟨B, hb, ha⟩ := h
    exact ⟨c • B, Submodule.smul_mem _ c hb, fun f v he => congrArg (c • ·) (ha f v he)⟩

variable {P} {I : Type v} {B : I → T.space →ₗ[ℂ] ℂ}

theorem BasisOn.range_eq (h : P.BasisOn B) (hB : LinearIndependent ℂ B) :
    P.transported = Set.range B := by
  refine Set.Subset.antisymm h.normalized ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨E, hE, he⟩ := h.unipotent i
  obtain ⟨C, hc, he'⟩ := P.span_transport E hE
  have hbc := he.unique_ambient he' P.exists_test
  by_contra hi
  have hsub : P.transported ⊆ B '' (Set.univ \ {i}) := by
    intro y hy
    obtain ⟨l, rfl⟩ := h.normalized hy
    exact ⟨l, ⟨Set.mem_univ _, fun hl => hi ((show l = i from hl) ▸ hy)⟩, rfl⟩
  apply one_ne_zero (hB.eq_zero_of_smul_mem_span i 1 _)
  rw [one_smul, hbc]
  exact Submodule.span_mono hsub hc

theorem transported_ordinary (R : J.GermTransport A D .ordinary) :
    R.transported = Set.range R.ordinary := by
  ext B
  constructor
  · rintro ⟨⟨E, hE⟩, rfl⟩
    obtain ⟨a, rfl⟩ := show E ∈ Set.range (D.invariantUnipAt k) from hE
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨_, show D.invariant a.val ∈ Set.range (D.invariantUnipAt k) from ⟨a, rfl⟩⟩, rfl⟩

theorem transported_stable (R : J.GermTransport A D .stable) :
    R.transported = Set.range R.stable := by
  ext B
  constructor
  · rintro ⟨⟨E, hE⟩, rfl⟩
    obtain ⟨a, rfl⟩ := show E ∈ Set.range D.stableUnip from hE
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨_, show D.endoscopic a.val ∈ Set.range D.stableUnip from ⟨a, rfl⟩⟩, rfl⟩

end JordanSlice.GermTransport
end Langlands.Stabilization.Geometric.Descent

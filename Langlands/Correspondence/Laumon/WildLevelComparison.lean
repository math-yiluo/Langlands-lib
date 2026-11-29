import Langlands.Correspondence.Laumon.SpecialCoverMonodromy
import Langlands.Correspondence.Laumon.EndWildInertiaPGroup
import Langlands.CategoryTheory.Galois.FiberKernels
import Langlands.GroupTheory.UniqueSylowElements

/-!
# Special covers through a tame level

Katz proves his Main Theorem (1.4.1) (Katz 1986, p. 76; proof on pp. 77–79) by passing to a tame
Galois cover of `𝔾_m` (a Kummer cover of exponent prime to `p` over a finite Galois extension of
the constants containing the roots of unity), above which special covers and covers of the
punctured end have `p`-group monodromy, and by comparing these with covers of the affine line
(Proposition (1.4.2), p. 79). This module states two consequences of that comparison above a tame
level as `WildLevelComparisonStatement`, in terms of the local monodromy
`ρ = gmLocalMonodromy k e` and the kernels of fibre actions, and proves that, with the tame
comparison `TamePuncturedLineEquivalenceStatement`, they imply the group form
`SpecialCoverMonodromyStatement` of Katz's theorem
(`specialCoverMonodromy_of_wildLevelComparison`).

The level is given by a cover `X` of `𝔾_m` tame at `0` and `∞` through the kernel
`fiberKernel F X` of the action of `π₁(𝔾_m)` on the whole fibre of `X`. This kernel is the
fundamental group of the connected Galois cover whose fibre is the quotient of `π₁(𝔾_m)` by it
(the Galois closure of `X` when `X` is connected), so the conditions of the statement concern the
inverse images to that Galois cover, not to `X` itself.

The reduction uses that the wild inertia of the end field acts through `p`-groups
(`exists_pow_mem_of_mem_endWildInertia`): for a special cover `E` the automorphisms acting on its
fibre through the unique Sylow `p`-subgroup of the geometric monodromy group form the kernel of
a cover tame at both ends (`exists_tame_level_of_specialCover`), and for a cover `D` of the
punctured end a compactness argument gives a cover `X` tame at both ends such that every `σ` with
`ρ σ` in the kernel of `X` has a power `σ ^ p ^ n` acting trivially on the fibre of `D`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory Langlands.CategoryTheory.Galois

namespace Langlands.Henniart.Laumon

section Tame

variable (k : Type u) [Field k]

/-- The local monodromy homomorphism at an end is continuous. -/
theorem gmLocalMonodromy_continuous (e : FourierEnd) : Continuous (gmLocalMonodromy k e) :=
  (Scheme.FiniteEtale.continuous_pullbackPathHom _ _).comp
    (fieldGaloisToAut_isHomeomorph (endField k) (endGenericClosure k)).continuous

/-- The wild inertia of the end field is contained in its inertia group, the tame closure
containing the maximal unramified extension. -/
theorem mem_fixingSubgroup_endUnramifiedField_of_mem_endWildInertia
    {σ : Gal(endGenericClosure k/endField k)} (hσ : σ ∈ endWildInertia k) :
    σ ∈ (endUnramifiedField k).fixingSubgroup := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx => ?_
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x
    (IntermediateField.adjoin.mono _ _ _ Set.subset_union_left hx)

/-- The initial cover is tame at every end: its fibres are empty. -/
theorem isTameCoverAt_initial (e : FourierEnd) :
    IsTameCoverAt k e (⊥_ (gmOpen k : Scheme.{u}).FiniteEtale) := by
  intro σ _
  refine (mem_fiberKernel_iff (Scheme.FiniteEtale.fiber (gmEndPoint k e))).mp ?_
  rw [fiberKernel_eq_top_of_isInitial _ initialIsInitial]
  exact Subgroup.mem_top _

/-- A coproduct of two covers tame at an end is tame at that end. -/
theorem isTameCoverAt_coprod (e : FourierEnd) {X Y : (gmOpen k : Scheme.{u}).FiniteEtale}
    (hX : IsTameCoverAt k e X) (hY : IsTameCoverAt k e Y) : IsTameCoverAt k e (X ⨿ Y) := by
  intro σ hσ
  refine (mem_fiberKernel_iff (Scheme.FiniteEtale.fiber (gmEndPoint k e))).mp ?_
  rw [fiberKernel_coprod]
  exact ⟨(mem_fiberKernel_iff _).mpr (hX σ hσ), (mem_fiberKernel_iff _).mpr (hY σ hσ)⟩

/-- Tameness at `0` and `∞` is tameness at an end `e` and at its opposite: the ends `0'` and `∞'`
of the dual line have the same maps to `𝔾_m` as `0` and `∞`. -/
theorem isTameCoverAt_zero_and_infinity_iff (e : FourierEnd)
    (X : (gmOpen k : Scheme.{u}).FiniteEtale) :
    IsTameCoverAt k .zero X ∧ IsTameCoverAt k .infinity X ↔
      IsTameCoverAt k e X ∧ IsTameCoverAt k e.opposite X := by
  cases e
  · exact Iff.rfl
  · exact and_comm
  · exact Iff.rfl
  · exact and_comm

end Tame

/-- **Comparison above a tame level** (two consequences of Katz 1986, Main Theorem (1.4.1), p. 76,
in the setting of its proof, pp. 77–79, with Proposition (1.4.2), p. 79). For a finite field `k` of
characteristic `p`, an end `e` and a finite étale cover `X` of `𝔾_m` tame at `0` and at `∞`, write
`ρ = gmLocalMonodromy k e`, `F = fiber (gmEndPoint k e)` and `F'` for the fibre functor of
`η_e = Spec (endField k)` at `fieldGeometricPoint`. The automorphisms acting trivially on the
whole fibre `F.obj X` form the fundamental group of the connected Galois cover with fibre
`Aut F ⧸ fiberKernel F X`, so the hypotheses on `E` and `D` below say that their inverse images to
that Galois cover, and to its punctured end, have `p`-group monodromy. Then:

1. for every cover `E` of `𝔾_m` tame at `e.opposite` such that every `g : Aut F` acting trivially
   on `F.obj X` has a `p`-power power acting trivially on `F.obj E`, every `g` acting trivially on
   `F.obj X` acts on `F.obj E` as some `ρ σ`: `g⁻¹ * ρ σ` acts trivially on `F.obj E`;
2. for every finite étale cover `D` of `η_e` such that every `σ` with `ρ σ` acting trivially on
   `F.obj X` has a `p`-power power acting trivially on `F'.obj D`, there is a special cover `E`
   relative to `e` such that every `σ` with `ρ σ` acting trivially on `F.obj E` acts trivially on
   `F'.obj D`. -/
def WildLevelComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (e : FourierEnd) (X : (gmOpen k : Scheme.{u}).FiniteEtale),
    IsTameCoverAt k .zero X → IsTameCoverAt k .infinity X →
      (∀ E : (gmOpen k : Scheme.{u}).FiniteEtale, IsTameCoverAt k e.opposite E →
        (∀ g ∈ fiberKernel (Scheme.FiniteEtale.fiber (gmEndPoint k e)) X, ∃ n : ℕ,
          g ^ (ringChar k) ^ n ∈ fiberKernel (Scheme.FiniteEtale.fiber (gmEndPoint k e)) E) →
        ∀ g ∈ fiberKernel (Scheme.FiniteEtale.fiber (gmEndPoint k e)) X,
          ∃ σ : Gal(endGenericClosure k/endField k),
            g⁻¹ * gmLocalMonodromy k e σ ∈
              fiberKernel (Scheme.FiniteEtale.fiber (gmEndPoint k e)) E) ∧
      ∀ D : (puncturedEnd k e).FiniteEtale,
        (∀ σ : Gal(endGenericClosure k/endField k),
          gmLocalMonodromy k e σ ∈ fiberKernel (Scheme.FiniteEtale.fiber (gmEndPoint k e)) X →
            ∃ n : ℕ, fieldGaloisToAut (endField k) (endGenericClosure k) σ ^ (ringChar k) ^ n ∈
              fiberKernel (Scheme.FiniteEtale.fiber
                (fieldGeometricPoint (endField k) (endGenericClosure k))) D) →
        ∃ E : (gmOpen k : Scheme.{u}).FiniteEtale,
          specialCover k e E ∧ ∀ σ : Gal(endGenericClosure k/endField k),
            gmLocalMonodromy k e σ ∈ fiberKernel (Scheme.FiniteEtale.fiber (gmEndPoint k e)) E →
              fieldGaloisToAut (endField k) (endGenericClosure k) σ ∈
                fiberKernel (Scheme.FiniteEtale.fiber
                  (fieldGeometricPoint (endField k) (endGenericClosure k))) D

section Level

variable (k : Type u) [Field k] [Finite k]

/-- **A tame level for a special cover.** Let `E` be a special cover relative to `e`, and suppose
that `ρ = gmLocalMonodromy k e` maps the inertia group of the end field into the geometric
fundamental group. There is a cover `X` of `𝔾_m`, tame at `e` and at `e.opposite`, such that
every automorphism of the fibre functor at `gmEndPoint k e` acting trivially on the fibre of `X`
has a `p`-power power acting trivially on the fibre of `E`: the automorphisms acting on the fibre
of `E` through the unique Sylow `p`-subgroup of the geometric monodromy group form the kernel of
the action on the fibre of `X`. -/
theorem exists_tame_level_of_specialCover (e : FourierEnd)
    (h3 : ∀ σ ∈ (endUnramifiedField k).fixingSubgroup,
      gmLocalMonodromy k e σ ∈ gmGeometricSubgroup k (gmEndPoint k e))
    {E : (gmOpen k : Scheme.{u}).FiniteEtale} (hE : specialCover k e E) :
    ∃ X : (gmOpen k : Scheme.{u}).FiniteEtale,
      IsTameCoverAt k e X ∧ IsTameCoverAt k e.opposite X ∧
        ∀ g ∈ fiberKernel (Scheme.FiniteEtale.fiber (gmEndPoint k e)) X, ∃ n : ℕ,
          g ^ (ringChar k) ^ n ∈ fiberKernel (Scheme.FiniteEtale.fiber (gmEndPoint k e)) E := by
  classical
  let F := Scheme.FiniteEtale.fiber (gmEndPoint k e)
  let t : Aut F →* Equiv.Perm (F.obj E) := MulAction.toPermHom (Aut F) (F.obj E)
  let Q : Subgroup (Equiv.Perm (F.obj E)) := t.range
  let H : Subgroup (Equiv.Perm (F.obj E)) := gmGeometricMonodromyGroup k (gmEndPoint k e) E
  have : Subsingleton (Sylow (ringChar k) H) := hE.2
  have hnorm : ∀ g ∈ Q, ∀ x ∈ H, g * x * g⁻¹ ∈ H := by
    rintro _ ⟨γ, rfl⟩ _ ⟨h, hh, rfl⟩
    refine ⟨γ * h * γ⁻¹, ?_, by simp only [map_mul, map_inv]; rfl⟩
    exact (MonoidHom.normal_ker _).conj_mem h hh γ
  obtain ⟨N, hN, hmem⟩ :=
    Langlands.GroupTheory.exists_normal_subgroup_mem_iff_exists_pow (p := ringChar k) Q H hnorm
  have hq : IsOpen ((t.rangeRestrict).ker : Set (Aut F)) := by
    rw [MonoidHom.ker_rangeRestrict]
    exact isOpen_fiberKernel F E
  obtain ⟨X, hX⟩ := exists_fiberKernel_eq_comap F t.rangeRestrict hq N
  have hXmem : ∀ g : Aut F,
      g ∈ fiberKernel F X ↔ t g ∈ H ∧ ∃ n : ℕ, t g ^ (ringChar k) ^ n = 1 := by
    intro g
    rw [hX, Subgroup.mem_comap, hmem]
    rfl
  have hEX : fiberKernel F E ≤ fiberKernel F X := by
    intro g hg
    have hg1 : t g = 1 := hg
    rw [hXmem, hg1]
    exact ⟨H.one_mem, 0, one_pow _⟩
  refine ⟨X, fun σ hσ => (mem_fiberKernel_iff F).mp ?_, fun σ hσ => ?_, fun g hg => ?_⟩
  · rw [hXmem]
    refine ⟨⟨_, h3 σ (mem_fixingSubgroup_endUnramifiedField_of_mem_endWildInertia k hσ), rfl⟩, ?_⟩
    obtain ⟨n, hn⟩ := exists_pow_mem_of_mem_endWildInertia k hσ
      (U := (fiberKernel F E).comap (gmLocalMonodromy k e))
      ((isOpen_fiberKernel F E).preimage (gmLocalMonodromy_continuous k e))
    refine ⟨n, ?_⟩
    have h1 : t (gmLocalMonodromy k e (σ ^ ringChar k ^ n)) = 1 := hn
    rwa [map_pow, map_pow] at h1
  · have h' := fiberKernel_le_of_fiberKernel_le F
      (Scheme.FiniteEtale.fiber (gmEndPoint k e.opposite)) hEX
    exact (mem_fiberKernel_iff _).mp (h' ((mem_fiberKernel_iff _).mpr (hE.1 σ hσ)))
  · obtain ⟨-, n, hn⟩ := (hXmem g).mp hg
    refine ⟨n, ?_⟩
    change t (g ^ ringChar k ^ n) = 1
    rw [map_pow, hn]

end Level

/-- **Katz's theorem from the tame comparison and the comparison above a tame level.**
`TamePuncturedLineEquivalenceStatement` and `WildLevelComparisonStatement` imply
`SpecialCoverMonodromyStatement`. -/
theorem specialCoverMonodromy_of_wildLevelComparison
    (hT : TamePuncturedLineEquivalenceStatement.{u}) (hWL : WildLevelComparisonStatement.{u}) :
    SpecialCoverMonodromyStatement.{u} := by
  intro k _ _ e
  obtain ⟨hT1, hT2, hT3, -⟩ := hT k e
  let F := Scheme.FiniteEtale.fiber (gmEndPoint k e)
  refine ⟨fun E hE g => ?_, fun D => ?_⟩
  · obtain ⟨X, hXe, hXo, hXp⟩ := exists_tame_level_of_specialCover k e hT3 hE
    obtain ⟨hX0, hXi⟩ := (isTameCoverAt_zero_and_infinity_iff k e X).mpr ⟨hXe, hXo⟩
    obtain ⟨σ, hσ⟩ := hT2 g
    have hσX : g⁻¹ * gmLocalMonodromy k e σ ∈ fiberKernel F X :=
      (mem_fiberKernel_iff F).mpr (hσ X ⟨hX0, hXi⟩)
    obtain ⟨τ, hτ⟩ := (hWL k e X hX0 hXi).1 E hE.1 hXp _ (inv_mem hσX)
    refine ⟨σ * τ, ?_⟩
    rw [inv_inv] at hτ
    rwa [map_mul, ← mul_assoc]
  · let F' := Scheme.FiniteEtale.fiber (fieldGeometricPoint (endField k) (endGenericClosure k))
    let φ := fieldGaloisToAut (endField k) (endGenericClosure k)
    let V : Subgroup Gal(endGenericClosure k/endField k) := (fiberKernel F' D).comap φ
    have hVopen : IsOpen (V : Set Gal(endGenericClosure k/endField k)) :=
      (isOpen_fiberKernel F' D).preimage
        (fieldGaloisToAut_isHomeomorph (endField k) (endGenericClosure k)).continuous
    have hVn : V.Normal := inferInstance
    obtain ⟨X, ⟨hX0, hXi⟩, hXW⟩ := exists_fiberKernel_comap_subset F (gmLocalMonodromy k e)
      (fun X => (isClosed_fiberKernel F X).preimage (gmLocalMonodromy_continuous k e))
      (fun X => IsTameCoverAt k .zero X ∧ IsTameCoverAt k .infinity X)
      ⟨isTameCoverAt_initial k _, isTameCoverAt_initial k _⟩
      (fun X Y hX hY => ⟨isTameCoverAt_coprod k _ hX.1 hY.1, isTameCoverAt_coprod k _ hX.2 hY.2⟩)
      (W := ((V ⊔ endWildInertia k : Subgroup Gal(endGenericClosure k/endField k)) :
        Set Gal(endGenericClosure k/endField k)))
      (Subgroup.isOpen_mono le_sup_left hVopen)
      (fun σ hσ => (le_sup_right : endWildInertia k ≤ V ⊔ endWildInertia k)
        ((hT1 σ).mp fun Y hY x => (mem_fiberKernel_iff F).mp (hσ Y hY) x))
    refine (hWL k e X hX0 hXi).2 D fun σ hσ => ?_
    have hσW := hXW σ hσ
    rw [Subgroup.normal_mul] at hσW
    obtain ⟨v, hv, w, hw, rfl⟩ := Set.mem_mul.mp hσW
    obtain ⟨n, hn⟩ := exists_pow_mem_of_mem_endWildInertia k hw hVopen
    refine ⟨n, ?_⟩
    have h1 : (v * w) ^ ringChar k ^ n ∈ V :=
      Langlands.GroupTheory.mul_pow_mem_of_pow_mem V hv hn
    have h2 : φ ((v * w) ^ ringChar k ^ n) ∈ fiberKernel F' D := h1
    rwa [map_pow] at h2

end Langlands.Henniart.Laumon

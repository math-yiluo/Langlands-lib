import Langlands.Stabilization.Global.HeckeInduction

/-! # Proof of lower-degree induction in the preliminary comparison -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Stabilization.Global

universe u v w

variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Field K] [NumberField K] [Algebra F K] {A : CuspidalData.{u}}

namespace HeckeRelabel
variable (τ : HeckeRelabel A)

/-- A relabelling keeps the rank and the Arthur dimension of each block,
hence the degree of a formal sum. -/
theorem degree_act (s : FormalSum A.Class) : degree (τ.act s) = degree s := by
  unfold HeckeRelabel.act degree
  rw [Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun _ _ => rfl)

/-- A relabelling commutes with the (conjugate) duality of formal sums. -/
theorem dual_act (s : FormalSum A.Class) : dual A (τ.act s) = τ.act (dual A s) := by
  unfold HeckeRelabel.act dual
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun b _ => ?_
  show (⟨b.m, A.dual b.m (τ.map b.m b.label), b.n⟩ : Block A.Class) =
    ⟨b.m, τ.map b.m (A.dual b.m b.label), b.n⟩
  rw [τ.duality]

/-- A relabelling of a self-dual formal sum is self-dual. -/
theorem selfDual_act {s : FormalSum A.Class} (h : SelfDual A s) : SelfDual A (τ.act s) := by
  unfold SelfDual at h ⊢
  rw [dual_act, h]

end HeckeRelabel

namespace HeckeLower
variable {N : ℕ} {R : HeckeRanks F K A} (L : HeckeLower R N)

/-- Under the induction hypothesis, a usable lower label lies in the image of the
lower parameters: otherwise `Supported` kills the stable component and
`Exhaustive` empties the discrete fibre. -/
theorem occurs (hR : R.Below N) (h : L.Stable ∨ L.Discrete) : L.G.P.Occurs L.t L.c := by
  by_contra hno
  obtain ⟨hsupp, hexh⟩ := hR L.n L.lt L.G L.mem
  rcases h with ⟨f, hf, hne⟩ | hne
  · exact hne (hsupp L.t L.nonneg L.c hno f hf).2
  · exact Set.Nonempty.ne_empty hne (hexh L.t L.nonneg L.c hno)

/-- A usable lower label has a transported parameter. -/
theorem summands_nonempty (hR : R.Below N) (h : L.Stable ∨ L.Discrete) :
    L.summands.Nonempty := by
  obtain ⟨ψ, ht, hc⟩ := L.occurs hR h
  exact ⟨L.τ.act ψ.val.val, ψ, ht, hc, rfl⟩

/-- Every transported parameter of a lower label has the lower degree and is self-dual. -/
theorem of_mem_summands {s : FormalSum A.Class} (hs : s ∈ L.summands) :
    degree s = L.n ∧ SelfDual A s := by
  obtain ⟨ψ, -, -, rfl⟩ := hs
  exact ⟨(L.τ.degree_act _).trans ψ.val.property, L.τ.selfDual_act ψ.property⟩

end HeckeLower

/-- Lower-degree support supplies the parameters of the factors; at a label outside
the image this excludes both proper sources and empties every proper selection. -/
theorem heckeInduction : HeckeInductionStatement.{u, v, w} := by
  intro hB F _ _ K _ _ _ A N Z P R hR hS
  have lower : ∀ L : HeckeLower R N, L.Stable ∨ L.Discrete →
      L.summands.Nonempty ∧ ∀ s ∈ L.summands, degree s = L.n ∧ SelfDual A s :=
    fun L h => ⟨L.summands_nonempty hR h, fun s hs => L.of_mem_summands hs⟩
  have product : ∀ t c, P.ProductSource R t c → ∃ s r, P.ProductBlocks t c s r := by
    rintro t c ⟨L, M, hLM, hL, hM, hread⟩
    obtain ⟨s, hs⟩ := L.summands_nonempty hR (Or.inl hL)
    obtain ⟨r, hr⟩ := M.summands_nonempty hR (Or.inl hM)
    obtain ⟨hsd, hss⟩ := L.of_mem_summands hs
    obtain ⟨hrd, hrs⟩ := M.of_mem_summands hr
    refine ⟨s, r, ?_, ?_, ?_, hss, hrs, hread s hs r hr⟩
    · rw [hsd]; exact L.G.P.positive
    · rw [hrd]; exact M.G.P.positive
    · rw [hsd, hrd, hLM]
  have levi : ∀ t c, P.LeviSource R t c → ∃ s r, P.LeviBlocks t c s r := by
    rintro t c ⟨s, hpos, ⟨hdeg, hcomp⟩ | ⟨L, hdeg, hL, hcomp⟩⟩
    · refine ⟨s, 0, hpos, ?_, ?_, hcomp⟩
      · show 2 * degree s + (Multiset.map Block.degree 0).sum = N
        rw [Multiset.map_zero, Multiset.sum_zero, add_zero, hdeg]
      · show Multiset.map (dualBlock A) 0 = 0
        exact Multiset.map_zero _
    · obtain ⟨r, hr⟩ := L.summands_nonempty hR (Or.inr hL)
      obtain ⟨hrd, hrs⟩ := L.of_mem_summands hr
      exact ⟨s, r, hpos, by rw [hrd, hdeg], hrs, hcomp r hr⟩
  refine ⟨lower, fun t c => ⟨product t c, levi t c, fun hno => ?_⟩⟩
  have hblocks := (hB P hS t c).2.2.2 hno
  have hprod : ¬ P.ProductSource R t c := fun h => by
    obtain ⟨s, r, hsr⟩ := product t c h
    exact (hblocks s r).1 hsr
  have hlevi : ¬ P.LeviSource R t c := fun h => by
    obtain ⟨s, r, hsr⟩ := levi t c h
    exact (hblocks s r).2 hsr
  refine ⟨hprod, hlevi, ?_⟩
  intro X _ _ V _ _ _ κ H S J q hsrc a ha j
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  exact hlevi (hsrc a ha j ⟨x, hx⟩)

end Langlands.Stabilization.Global

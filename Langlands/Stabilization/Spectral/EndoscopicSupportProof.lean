import Langlands.Stabilization.Spectral.EndoscopicSupport
import Langlands.Stabilization.Spectral.StableTraceBasisProof
import Langlands.Stabilization.Spectral.StablePartsProof

/-! # Passing between projected stability and global stable support -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Module
open scoped CategoryTheory.MonObj InnerProductSpace

namespace Langlands.Stabilization.Spectral

open Global Global.AdelicGroupPoints TraceFormula.TwistedDiscrete AdelicTwist.Stability TraceBasis

universe v w j k e l z

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram V W : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
  {A : D.Stability} {a : I → ℂ}

/-- A null product remains a null product when new places are displayed. -/
theorem AdelicTwist.Stability.nullTests_mono (hVW : V ⊆ W) :
    A.nullTests K V ⊆ A.nullTests K W := by
  classical
  rintro f ⟨h, hf, u, hu, hn⟩
  let k : ∀ v : Place F, PlaceGroupPoints F G v → ℂ
    | .inl w => h (.inl w)
    | .inr p => if p ∈ V then h (.inr p) else fun y => if y ∈ K.L p then 1 else 0
  have he : ∀ v ∈ places V, k v = h v := by
    rintro (w | p) hv
    · rfl
    · exact ite_eq_left (Finset.inr_mem_disjSum.mp hv)
  have hs : places V ⊆ places W := Finset.disjSum_mono (Finset.Subset.refl _) hVW
  refine ⟨k, ?_, u, hs hu, by rwa [he u hu]⟩
  intro x
  rw [hf x]
  by_cases hW : ∀ p ∉ W, atPlace F G (.inr p) x ∈ K.L p
  · rw [ite_eq_left hW]
    by_cases hV : ∀ p ∉ V, atPlace F G (.inr p) x ∈ K.L p
    · rw [ite_eq_left hV]
      refine Finset.prod_subset_one_on_sdiff hs ?_ fun v hv => by rw [he v hv]
      rintro (w | p) hp
      · simp [places] at hp
      · have hp' : p ∉ V := fun h => (Finset.mem_sdiff.mp hp).2 (Finset.inr_mem_disjSum.mpr h)
        simp [k, hp', hV p hp']
    · rw [ite_eq_right hV]
      push Not at hV
      obtain ⟨p, hp, hx⟩ := hV
      have hpW : p ∈ W := Classical.byContradiction fun h => hx (hW p h)
      exact (Finset.prod_eq_zero (Finset.inr_mem_disjSum.mpr hpW) (by simp [k, hp, hx])).symm
  · have hV : ¬∀ p ∉ V, atPlace F G (.inr p) x ∈ K.L p :=
      fun t => hW fun p hp => t p fun h => hp (hVW h)
    rw [ite_eq_right hW, ite_eq_right hV]

/-- The same fixed vector works after enlarging the set of places. -/
theorem AdelicSpectrum.UnramifiedOff.mono (ha : S.UnramifiedOff a V) (hVW : V ⊆ W) :
    S.UnramifiedOff a W := by
  intro i hi
  obtain ⟨v, hv, h⟩ := ha i hi
  refine ⟨v, hv, fun x hx => h x ⟨hx.1, fun p hp => hx.2.1 p (hVW hp), ?_⟩⟩
  intro p _
  by_cases hp : p ∈ W
  · rw [hx.2.1 p hp]
    exact (K.L p).one_mem
  · exact hx.2.2 p hp

/-- Both changes in coordinates preserve the projected trace. -/
theorem AdelicSpectrum.EndoscopicBasis.trace_coeff
    (ha : S.FiniteAtLabel a) (hV : ram ⊆ V)
    {ν : CanonicalInfinitesimalCharacter F G D.smooth} {c : K.Character V}
    (X : AdelicSpectrum.EndoscopicBasis.{v,w,j,k,e,l,z} S A V ν c) :
    TraceBasis.FiniteAtTypes (displayedTypes D K V) X.endoscopic (X.coeff a) ∧
      TraceBasis.trace X.endoscopic (X.coeff a) = S.trace (S.part a V ν c) := by
  have h := (adelicTraceBases.{v,w,0,0,0,0,0,0} S V hV ν c).1 a
  obtain ⟨_, hm, _, ht⟩ := X.toStandard _ (h.1.mpr (ha V hV ν c))
  obtain ⟨_, hn, _, ht'⟩ := X.toEndoscopic _ hm
  refine ⟨hn, funext fun f => ?_⟩
  exact (ht' f).trans ((ht f).trans ((h.2 f).trans (S.trace_part a V ν c f).symm))

/-- Stability of a semi-finite trace is equivalent to stable support in each
endoscopic expansion on the specified cofinal family of levels. -/
theorem endoscopicSupport : EndoscopicSupportStatement.{v,w,j,k,e,l,z} := by
  classical
  intro F _ _ G _ _ _ D K ram I S A N a ha
  have part : ∀ V, ram ⊆ V → ∀ ν c (X : AdelicSpectrum.EndoscopicBasis.{v,w,j,k,e,l,z} S A V ν c),
      X.StableSupport a ↔ A.StableAt K V (S.trace (S.part a V ν c)) := by
    intro V hV ν c X
    obtain ⟨hfin, he⟩ := X.trace_coeff ha.finite_at_label hV
    obtain ⟨E, _, _, L, P, Q, B, levi, level, Z, _, χ, cusp, _, hQ, _, _, horth, hz, hf, hc⟩ :=
      X.realizes
    rw [← he, hQ]
    rw [hQ] at hfin
    exact (stableTraceBasis A K V L Q X.factors horth hz hf levi level χ cusp hc (X.coeff a) hfin).symm
  refine ⟨part, ?_⟩
  intro W hW hu rows hd hp hi X
  constructor
  · intro hs V hV ν c
    have h := hW.trans hV
    exact (part V h ν c _).mpr ((stableParts S A N a V h (hu.mono hV)).1 rows hd hp (hi V hV) hs ν c)
  · intro hs
    refine ⟨ha, ?_⟩
    intro V hV f hf
    have h : W ⊆ W ∪ V := Finset.subset_union_left
    refine (stableParts S A N a (W ∪ V) (hW.trans h) (hu.mono h)).2 ha ?_ f
      (nullTests_mono Finset.subset_union_right hf)
    exact fun ν c => (part _ (hW.trans h) ν c _).mp (hs _ h ν c)

end Langlands.Stabilization.Spectral

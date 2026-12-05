import Langlands.Covering.KazhdanPatterson.KPBorelJacquetCriterion
import Langlands.Representation.SubrepresentationLattice

/-!
# Images as intersections of kernels and kernels as sums of images

Two consequences of the Borel Jacquet criterion `le_of_kpBorelJacquetCriterion` for
intertwiners between genuine principal series of a Kazhdan–Patterson cover of `GL_r` at regular
central character.

* `range_eq_iInf_ker_of_kpBorelJacquet`: an intertwiner `I : V(R₀) → V(R)` whose image is killed
  by a family `J i : V(R) → V(R i)` has image exactly `⨅ i, ker (J i)`, provided `I ≠ 0` and every
  nontrivial Weyl twist of the central character of `R` is reached by some nonzero composite
  `T ∘ J i`.
* `ker_eq_iSup_range_of_kpBorelJacquet`: an intertwiner `I : V(R) → V(R₀)` that kills the images
  of a family `J i : V(R i) → V(R)` has kernel exactly `⨆ i, range (J i)`, provided `I ≠ 0`, the
  central character of `R₀` is the `w₀`-twist of that of `R`, and every other Weyl twist is
  reached by some nonzero composite `T ∘ J i`.

These are the shapes of Kazhdan–Patterson, Theorem I.2.9(c) and (d). Kazhdan–Patterson,
Proposition I.2.1 and Lemma I.2.7 enter as the hypotheses `KPPrincipalBorelJacquetStatement` and
`KPPrincipalBorelAdjunctionStatement`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

private theorem exists_apply_ne_zero {P Q : KPPrincipalSeriesCharacter σ D ε}
    {f : KPPrincipalSeriesIntertwiner hn P Q} (hf : f ≠ 0) : ∃ v, f v ≠ 0 := by
  by_contra hc
  push Not at hc
  exact hf (Representation.IntertwiningMap.ext (LinearMap.ext fun v => hc v))

/-- An intertwiner `I : V(R₀) → V(R)`, with `R` of regular central character, whose image is
killed by every `J i`, has image `⨅ i, ker (J i)` when `I ≠ 0` and each nontrivial Weyl twist of
the central character of `R` is the central character of the target of some nonzero composite
`T ∘ J i`. -/
theorem range_eq_iInf_ker_of_kpBorelJacquet (hBJ : KPPrincipalBorelJacquetStatement.{u})
    (hAdj : KPPrincipalBorelAdjunctionStatement.{u})
    {R₀ R : KPPrincipalSeriesCharacter σ D ε} (hreg : IsKPRegular σ R.centralCharacter)
    (I : KPPrincipalSeriesIntertwiner hn R₀ R) (hI : I ≠ 0)
    {ι : Type*} {Rout : ι → KPPrincipalSeriesCharacter σ D ε}
    (J : ∀ i, KPPrincipalSeriesIntertwiner hn R (Rout i))
    (hJI : ∀ i, (J i).comp I = 0)
    (h : ∀ w : Equiv.Perm (Fin r), w ≠ 1 →
      ∃ (g : σ.Extension) (hg : projection σ g = permutation r F w)
        (R' : KPPrincipalSeriesCharacter σ D ε) (i : ι)
        (T : KPPrincipalSeriesIntertwiner hn (Rout i) R'),
        R'.centralCharacter = kpWeylTwist σ hg R.centralCharacter ∧ T.comp (J i) ≠ 0) :
    I.range = ⨅ i, (J i).ker := by
  have hle : I.range ≤ ⨅ i, (J i).ker := by
    rintro _ ⟨v, rfl⟩
    refine (Subrepresentation.mem_iInf _ _).mpr fun i => ?_
    exact DFunLike.congr_fun (hJI i) v
  refine le_antisymm hle (le_of_kpBorelJacquetCriterion σ D hn ε hBJ hAdj R hreg hle ?_)
  intro w
  by_cases hw : w = 1
  · subst hw
    have h1 : projection σ 1 = permutation r F 1 := by rw [map_one, map_one]
    obtain ⟨v, hv⟩ := exists_apply_ne_zero hI
    exact ⟨1, h1, R, Representation.IntertwiningMap.id _,
      (kpWeylTwist_one σ h1 R.centralCharacter).symm, Or.inl ⟨I v, ⟨v, rfl⟩, hv⟩⟩
  · obtain ⟨g, hg, R', i, T, hR', hT⟩ := h w hw
    obtain ⟨v, hv⟩ := exists_apply_ne_zero hT
    refine ⟨g, hg, R', T.comp (J i), hR', Or.inr ⟨⟨v, hv⟩, fun x hx => ?_⟩⟩
    have hx' : J i x = 0 := (Subrepresentation.mem_iInf _ _).mp hx i
    change T (J i x) = 0
    rw [hx', map_zero]

/-- An intertwiner `I : V(R) → V(R₀)`, with `R` of regular central character, that kills the
image of every `J i` has kernel `⨆ i, range (J i)` when `I ≠ 0`, the central character of `R₀`
is the `w₀`-twist of that of `R`, and each other Weyl twist of the central character of `R` is
the central character of the target of some nonzero composite `T ∘ J i`. -/
theorem ker_eq_iSup_range_of_kpBorelJacquet (hBJ : KPPrincipalBorelJacquetStatement.{u})
    (hAdj : KPPrincipalBorelAdjunctionStatement.{u})
    {R R₀ : KPPrincipalSeriesCharacter σ D ε} (hreg : IsKPRegular σ R.centralCharacter)
    (I : KPPrincipalSeriesIntertwiner hn R R₀) (hI : I ≠ 0)
    {w₀ : Equiv.Perm (Fin r)} {g₀ : σ.Extension} (hg₀ : projection σ g₀ = permutation r F w₀)
    (hR₀ : R₀.centralCharacter = kpWeylTwist σ hg₀ R.centralCharacter)
    {ι : Type*} {Rin : ι → KPPrincipalSeriesCharacter σ D ε}
    (J : ∀ i, KPPrincipalSeriesIntertwiner hn (Rin i) R)
    (hIJ : ∀ i, I.comp (J i) = 0)
    (h : ∀ w : Equiv.Perm (Fin r), w ≠ w₀ →
      ∃ (g : σ.Extension) (hg : projection σ g = permutation r F w)
        (R' : KPPrincipalSeriesCharacter σ D ε) (i : ι)
        (T : KPPrincipalSeriesIntertwiner hn R R'),
        R'.centralCharacter = kpWeylTwist σ hg R.centralCharacter ∧ T.comp (J i) ≠ 0) :
    I.ker = ⨆ i, (J i).range := by
  have hle : (⨆ i, (J i).range) ≤ I.ker := by
    refine iSup_le fun i => ?_
    rintro _ ⟨u, rfl⟩
    exact DFunLike.congr_fun (hIJ i) u
  refine le_antisymm (le_of_kpBorelJacquetCriterion σ D hn ε hBJ hAdj R hreg hle ?_) hle
  intro w
  by_cases hw : w = w₀
  · subst hw
    exact ⟨g₀, hg₀, R₀, I, hR₀, Or.inr ⟨exists_apply_ne_zero hI, fun x hx => hx⟩⟩
  · obtain ⟨g, hg, R', i, T, hR', hT⟩ := h w hw
    obtain ⟨u, hu⟩ := exists_apply_ne_zero hT
    exact ⟨g, hg, R', T, hR', Or.inl ⟨J i u, le_iSup (fun i => (J i).range) i ⟨u, rfl⟩, hu⟩⟩

end Langlands.KazhdanPatterson

import Langlands.Endoscopy.TransferFactor.WeilCoherencePinned
import Langlands.Endoscopy.TransferFactor.ChiEmbeddingMultiplicativeProof
import Langlands.Endoscopy.TransferFactor.ChiEmbeddingConjugacyProof

/-! # Proof of the coherence of the χ-data embeddings at admissible choices from pinned dual groups

The proof of `Weil.DeltaIIITwoChoiceCoherenceFromPinnedStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilCoherencePinned`), with general lemmas: the simple
dual Tits elements of a splitting realized by a pinned dual group satisfy `DualTits.SimpleLifts`
(`simpleLifts_of_pinnedDualGroup`), and `DualTits.SimpleLifts` with an injective torus embedding
gives the rigidity `IsDualTitsRigid` (`isDualTitsRigid_of_simpleLifts`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor

universe u v w x

section Rigid

variable {W : Type u} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {ι : Type v} {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} {b : P.Base} {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
  {x : ι → Multiplicative ℂ →* ComplexGL n}

/-- The predicate `IsDualSimpleTitsElement` for the simple root `i` depends on the root
homomorphisms only through `x i`. -/
theorem isDualSimpleTitsElement_congr {x' : ι → Multiplicative ℂ →* ComplexGL n} {i : ι}
    (hx : x i = x' i) {m : ComplexGL n} :
    IsDualSimpleTitsElement grp P j x i m ↔ IsDualSimpleTitsElement grp P j x' i m := by
  unfold IsDualSimpleTitsElement
  rw [hx]

/-- **Rigidity of dual Tits representatives** (LS §2.1): if the simple dual Tits elements exist
uniquely and satisfy the braid relations, and `j` is injective, two dual Tits representatives
that act alike on `j(T̂)` are equal. Each is the representative `DualTits.tits` of its Weyl
element (`DualTits.eq_tits`), which acts on `j(T̂)` as that element (`DualTits.tits_conj`); the
Weyl group acts faithfully on `T̂` (`DualTits.autDual_injective`). -/
theorem isDualTitsRigid_of_simpleLifts [Finite ι] [P.IsReduced]
    (h : DualTits.SimpleLifts grp b j x) (hj : Function.Injective j) :
    IsDualTitsRigid grp P b j x := by
  intro ω ω' m m' hm hm' hconj
  rw [DualTits.eq_tits h hm, DualTits.eq_tits h hm'] at hconj ⊢
  have hω : ω = ω' := by
    apply Subtype.ext
    apply DualTits.autDual_injective P
    intro t
    apply hj
    have e := hconj t
    rw [DualTits.tits_conj h, DualTits.tits_conj h] at e
    exact e
  rw [hω]

end Rigid

section Pinned

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {P : Cover.SplitPairing F K T I} {b : P.Base} {W : Type w} [Group W]
  {L : Generic.MatrixLGroup W}

/-- The splitting `(j, x)` of a pinned dual group `D` realized in `L` (torus embedding `j`,
simple root homomorphisms `x` on the simple roots) satisfies `DualTits.SimpleLifts`, given the
existence, uniqueness and braid relations of the simple dual Tits elements of pinned dual
groups. -/
theorem simpleLifts_of_pinnedDualGroup
    (hE : Cover.PinnedDualGroup.SimpleTitsExistsStatement.{u, v, w})
    (hU : Cover.PinnedDualGroup.SimpleTitsUniqueStatement.{u, v, w})
    (hB : Cover.PinnedDualGroup.BraidStatement.{u, v, w})
    (D : Cover.PinnedDualGroup P b L) {j : Cover.SplitDual F K T →* ComplexGL L.n}
    {x : I → Multiplicative ℂ →* ComplexGL L.n} (hj : D.torusEmbedding = j)
    (hx : ∀ i ∈ b.support, D.rootEmbedding i = x i) :
    DualTits.SimpleLifts L.group b j x := by
  subst hj
  refine ⟨fun a ha => ?_, fun m hm a c => ?_⟩
  · obtain ⟨m, hm⟩ := hE F K T I P b W L D a ha
    refine ⟨m, (isDualSimpleTitsElement_congr (hx a ha)).1 hm, fun m' hm' => ?_⟩
    exact hU F K T I P b W L D a ha m' m
      ((isDualSimpleTitsElement_congr (hx a ha)).2 hm') hm
  · exact hB F K T I P b W L D m
      (fun a => (isDualSimpleTitsElement_congr (hx a a.2)).2 (hm a)) a c

end Pinned

namespace Weil

/-- Langlands–Shelstad §§2.1, 2.5–2.6, data of `Weil.IsQuasiSplitTransferData`: the coherence of
the χ-data embeddings on both sides. The Galois compatibility of the root pairings and the
Γ-splittings come from the `Δ_III₂` field of the admissible choices; `DualTits.SimpleLifts`
comes from the pinned dual groups (`simpleLifts_of_pinnedDualGroup`), rigidity from
`isDualTitsRigid_of_simpleLifts`; multiplicativity is `chiEmbeddingMultiplicative` and conjugacy
is `chiEmbeddingConjugacy`. -/
theorem deltaIIITwoChoiceCoherenceFromPinned :
    DeltaIIITwoChoiceCoherenceFromPinnedStatement.{u} := by
  intro hChange hE hU hB hPin F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair
    art jH s₀ sH hData γH γG c hreg hc
  obtain ⟨⟨hRed, Ĝc, hjG, hxG⟩, hRedH, hH, Ĥc, hjH, hxH⟩ :=
    hPin F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hData γH γG c hreg hc
  obtain ⟨_, hP, hPH, -, -, _, ⟨hS, hSH, -⟩, -⟩ := hc.deltaIIITwo
  have := hRed
  have := hRedH
  have hSL : DualTits.SimpleLifts L.group c.base c.dualTorus c.rootHom :=
    simpleLifts_of_pinnedDualGroup hE hU hB Ĝc hjG hxG
  have hSLH : DualTits.SimpleLifts D.group c.baseH c.dualTorus c.rootHomH :=
    simpleLifts_of_pinnedDualGroup (L := ⟨L.n, D.group, hH⟩) hE hU hB Ĥc hjH hxH
  have hRig := isDualTitsRigid_of_simpleLifts hSL hS.injective
  have hRigH := isDualTitsRigid_of_simpleLifts hSLH hSH.injective
  exact ⟨⟨fun e he => chiEmbeddingMultiplicative L.group c.rootDatum c.base _ _ q c.weilChi
      c.dualTorus c.rootHom s₀ hP hS hSL e he,
    fun e e' he he' => chiEmbeddingConjugacy hChange L.group c.rootDatum c.base _ _ q c.weilChi
      c.dualTorus c.rootHom s₀ hP hS hRig e e' he he'⟩,
    ⟨fun e he => chiEmbeddingMultiplicative D.group c.rootDatumH c.baseH _ _ q c.weilChi
      c.dualTorus c.rootHomH sH hPH hSH hSLH e he,
    fun e e' he he' => chiEmbeddingConjugacy hChange D.group c.rootDatumH c.baseH _ _ q c.weilChi
      c.dualTorus c.rootHomH sH hPH hSH hRigH e e' he he'⟩⟩

end Weil

end Langlands.Endoscopy.TransferFactor

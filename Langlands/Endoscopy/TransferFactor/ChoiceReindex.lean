import Langlands.Endoscopy.TransferFactor.Relative
import Langlands.Endoscopy.TransferFactor.ChiEmbeddingReindex
import Langlands.GroupScheme.Reductive.RootDatumUniquenessProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence

/-! # Reindexing the root data of admissible choices

Two admissible choices for `(γ_H, γ_G)` that share the maximal torus `T` of `G` can carry
different root data of `(G_K, T_K)`. They differ by a reindexing of the roots
(`RootDatumUniquenessStatement`), and `Δ_0` only sees the root data through `Δ_III₂`, which is
unchanged by reindexing (`deltaIIITwo_reindex`). So a choice can be moved to the root data of
another choice without changing its admissibility or its `Δ_0`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

local instance choiceReindexBaseChangeAffine {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

section Factor

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
  (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
  (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
  (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
  (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)

/-- A root datum of `(G_K, T_K)` is the root datum of an admissible choice reindexed along a
bijection of the roots matching roots and coroots (Milne, Theorem 21.11). -/
theorem exists_rootDatum_reindex (hG : IsConnectedReductive G)
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (P' : RootPairing (rootFinset K c.inclusion) ℤ (splitCharacters F K c.torus)
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)))
    (hP' : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion) P') :
    ∃ π : rootFinset K c.inclusion ≃ rootFinset K c.inclusion,
      P'.toLinearMap = c.rootDatum.toLinearMap ∧ (∀ i, P'.root (π i) = c.rootDatum.root i) ∧
        ∀ i, P'.coroot (π i) = c.rootDatum.coroot i := by
  have : Smooth G.X.hom := hG.smooth
  have hiK : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion) :=
    (maximalTorusBaseChange F K G c.torus c.inclusion c.isMaximal.1 c.isMaximal.2.1).1
      c.isMaximal
  have hT := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) c.torus
    c.isMaximal.1
  obtain ⟨π, hr, hcr⟩ := rootDatumUniqueness K _ dG.isConnectedReductive _ hT _ hiK _ _
    c.rootDatum P' hc.rootDatum hP'
  exact ⟨π, hP'.1.trans hc.rootDatum.1.symm, congrFun hr, congrFun hcr⟩

variable (v : AbsoluteValue F ℝ)

/-- If `c` and the choices `c'` obtained from `c` by replacing `s_T`, the root data with their
bases, the embedding `T̂ → Ĝ` and the simple root homomorphisms are both admissible, then `c'`
can be reindexed to the root data `c.rootDatum`, `c.rootDatumH` of `c`: the reindexed choices are
admissible and have the same `Δ_0` as `c'`. -/
theorem exists_reindexed_choice (hG : IsConnectedReductive G)
    (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
    (c : QuasiSplitChoice F K L G H)
    (sT : Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ)
    (rootDatum : RootPairing (rootFinset K c.inclusion) ℤ (splitCharacters F K c.torus)
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)))
    (base : rootDatum.Base)
    (rootDatumH : RootPairing (rootFinsetFrom K c.inclusion c.inclusionH c.embedding) ℤ
      (splitCharacters F K c.torus)
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)))
    (baseH : rootDatumH.Base)
    (dualTorus : (Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ) →*
        ComplexGL L.n)
    (rootHom : rootFinset K c.inclusion → Multiplicative ℂ →* ComplexGL L.n)
    (rootHomH : rootFinsetFrom K c.inclusion c.inclusionH c.embedding →
      Multiplicative ℂ →* ComplexGL L.n)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
      { c with
        sT := sT, rootDatum := rootDatum, base := base, rootDatumH := rootDatumH,
        baseH := baseH, dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH }) :
    ∃ (base₂ : c.rootDatum.Base) (baseH₂ : c.rootDatumH.Base)
      (rootHom₂ : rootFinset K c.inclusion → Multiplicative ℂ →* ComplexGL L.n)
      (rootHomH₂ : rootFinsetFrom K c.inclusion c.inclusionH c.embedding →
        Multiplicative ℂ →* ComplexGL L.n),
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
          { c with
            sT := sT, base := base₂, baseH := baseH₂, dualTorus := dualTorus,
            rootHom := rootHom₂, rootHomH := rootHomH₂ } ∧
        deltaZero D q a₀ dsc pair s₀ sH v γG
            { c with
              sT := sT, base := base₂, baseH := baseH₂, dualTorus := dualTorus,
              rootHom := rootHom₂, rootHomH := rootHomH₂ } =
          deltaZero D q a₀ dsc pair s₀ sH v γG
            { c with
              sT := sT, rootDatum := rootDatum, base := base, rootDatumH := rootDatumH,
              baseH := baseH, dualTorus := dualTorus, rootHom := rootHom,
              rootHomH := rootHomH } := by
  obtain ⟨π, hpair, hroot, hcoroot⟩ :=
    exists_rootDatum_reindex D q a₀ dsc dG dH ℓ pair art jH s₀ sH hG hc rootDatum hc'.rootDatum
  obtain ⟨πH, hpairH, hrootH, hcorootH⟩ := exists_subpairing_reindex hpair hroot hcoroot
    hc.rootSubpairing hc'.rootSubpairing (hc'.rootsH.trans hc.rootsH.symm)
  obtain ⟨base₂, hb⟩ := exists_base_reindex hroot hcoroot base
  obtain ⟨baseH₂, hbH⟩ := exists_base_reindex hrootH hcorootH baseH
  refine ⟨base₂, baseH₂, fun i => rootHom (π i), fun i => rootHomH (πH i), ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hc'.deltaIIITwo
    exact { hc' with
      rootDatum := hc.rootDatum
      rootSubpairing := hc.rootSubpairing
      rootsH := hc.rootsH
      deltaIIITwo := ⟨w, (isDeltaIIITwoValue_reindex_iff D _ _ q hpair hroot hcoroot hb hpairH
        hrootH hcorootH hbH _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) s₀ sH w).1 hw⟩ }
  · unfold deltaZero
    dsimp only
    rw [deltaIIITwo_reindex D _ _ q hpair hroot hcoroot hb hpairH hrootH hcorootH hbH _ _ _ _
      (fun _ _ => rfl) (fun _ _ => rfl) s₀ sH]
    rfl

end Factor

end Langlands.Endoscopy.TransferFactor

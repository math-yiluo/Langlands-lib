import Langlands.Endoscopy.Cover.RootParameter
import Langlands.Endoscopy.Cover.ChiDataComparison
import Langlands.Endoscopy.Cover.ComparisonMatrices

/-! # Relative position of the two covered torus embeddings -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor LocalDuality Data Generic Parameter

universe u v w

/-- The matrix over `w` obtained from the section with dual coordinate `1` in
the covered torus L-group. -/
def coveredSection {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    {ρ : Representation ℤ Γ M} {t : TwoCocycle ρ}
    {W : Type w} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
    {n : ℕ} {B : Subgroup (ComplexGL n × W)} (f : weilPullback t q →ₜ* B)
    (w : W) : ComplexGL n := (f (weilPoint t q 1 w)).val.1

/-- Compare the sections before twisting, starting from a classical third-factor
cocycle and the two χ-comparison laws. -/
def TwistedSectionsStatement : Prop :=
  RootParameterStatement.{u,u,w} →
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [TopologicalSpace F] [TopologicalSpace K]
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (iG : T.toGrp ⟶ G) (iH : T.toGrp ⟶ H)
    (DG : CoverDatum F K T ↥(rootFinset K iG)) (DH : CoverDatum F K T ↥(rootFinset K iH))
    (S : Type u) [Finite S] (Q : CoverDatum F K T S)
    (i : DH.RootInclusion DG) (l : Q.RootInclusion DG),
    (∀ b, (i.index b).val = b.val) → (∀ b, b ∈ Set.range l.index ↔ b ∉ Set.range i.index) →
    ∀ (CG : DG.TitsSystem) (CH : DH.TitsSystem) (CQ : Q.TitsSystem) (p : DG.Gauge)
      (W : Type w) [Group W] [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K))
      (art : Subgroup W → W → Kˣ) (L : TwistedMatrixLGroup W) (aL : W → ComplexGL L.n)
      (D : EndoscopicDatum L aL)
      (hc : IsConnected ((fun g => (g, (1 : W))) ⁻¹' (D.group : Set (ComplexGL L.n × W))))
      (I IH : Type v) [Fintype I] [Fintype IH]
      (P : SplitPairing F K T I) (b : P.Base) (PH : SplitPairing F K T IH) (bH : PH.Base)
      (j : SplitDual F K T →* ComplexGL L.n) (x : I → Multiplicative ℂ →* ComplexGL L.n)
      (xH : IH → Multiplicative ℂ →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
      (fG : weilPullback (CG.cocycle p) q →ₜ* L.group)
      (fH : weilPullback (CH.cocycle (i.gauge p)) q →ₜ* D.group),
      let LH : MatrixLGroup W := ⟨L.n, D.group, hc⟩
      ChiComparisonLaw CG P b q art L.toMatrixLGroup j x s₀ p fG →
      ChiComparisonLaw CH PH bH q art LH j xH sH (i.gauge p) fH →
      DH.ParameterFormulas q art → Q.ParameterFormulas q art →
      let σ := characterLattice.galoisRepresentation F K T
      let ρ := torusAction F K T
      ∀ (χ : splitCharacters F K T → Kˣ → ℂˣ),
        let χQ := fun a => χ (l.index a).val
        (IsChiDatum σ (rootFinset K iG) χ ∧ IsContinuousChiDatum σ (rootFinset K iG) χ) →
        (IsChiDatum σ (rootFinset K iH) χ ∧ IsContinuousChiDatum σ (rootFinset K iH) χ) →
        DH.IsChi (χ ∘ Subtype.val) → DH.IsContinuous (χ ∘ Subtype.val) →
        Q.IsChi χQ → Q.IsContinuous χQ →
        ∀ (a : ordinaryCocycles ρ q),
          IsDeltaIIITwoCocycle D P b PH bH σ ρ q.toMonoidHom (weilChi q art χ) j x xH s₀ sH
            (fun w => AnalyticDual.character ρ (a.val w)) →
          let t := CQ.cocycle (l.gauge p)
          let k := sectionParameter j (coveredSection fH) (coveredSection fG)
          t = CG.cocycle p / CH.cocycle (i.gauge p) ∧
          (∀ w, coveredSection fH w = j (k w) * coveredSection fG w) ∧
          ∃! c : ParameterCochain t q, (∀ w, AnalyticDual.character ρ (c.val w) = k w) ∧
            ∀ C : Q.WeilChoice q, ∃ (r : ParameterCochain t q) (z : ordinaryCocycles ρ q),
              (∀ w, r.val w = C.chiParameter art (l.gauge p) χQ w) ∧
              (∀ w, c.val w = r.val w * z.val w) ∧
              (∃ d : AnalyticDual ρ, ∀ w, z.val w = d * a.val w * (q w • d⁻¹)) ∧
              ∀ {Y : Type u} [CommGroup Y] [TopologicalSpace Y]
                (M : ordinaryCocycles ρ q →* (Y →ₜ* ℂˣ)), IsOrdinaryTorusLLC ρ q M → M z = M a

end Langlands.Endoscopy.Cover

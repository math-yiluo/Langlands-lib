import Langlands.Endoscopy.Cover.Levi.Triangles
import Langlands.Endoscopy.Cover.Levi.RelativeLift
import Langlands.Endoscopy.Cover.Levi.WeilCriterion
import Langlands.Endoscopy.Cover.Levi.SignedOrdinary

/-! # Detecting the genuine character product on a twisted Levi over a local field -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open LocalDuality TransferFactor Parameter Generic CoveredLGroup GroupTheory TorusLLC

universe v r

set_option maxHeartbeats 2400000 in
/-- The root calculation at a fixed absolute Weil projection and normalized family.
The finite splitting field is embedded in the closure for all four signed sets at once. -/
def LeviLocalCriterionAt {F : Type} [NontriviallyNormedField F] [CharZero F] [LocallyCompactSpace F]
    {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (ω : W →ₜ* Gal(AlgebraicClosure F/F)) {recip : Reciprocity ω} (Λ : NormalizedFamily ω recip) : Prop :=
  ∀ (K : Type) [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K],
    Nonempty (K →ₐ[F] AlgebraicClosure F) ∧ ∀ (ιK : K →ₐ[F] AlgebraicClosure F),
    letI := ιK.toAlgebra
    letI : IsScalarTower F K (AlgebraicClosure F) :=
      IsScalarTower.of_algebraMap_eq fun x => (ιK.commutes x).symm
    let q := SplittingCorrespondence.projection K ω
    let art := SplittingCorrespondence.artin K ω recip
    let family := SplittingCorrespondence.ofAbsolute K ω Λ.correspondence
    ∀ (M G : GroupScheme (Spec (CommRingCat.of F))) (m : M ⟶ G) (hm : IsTwistedLevi m)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (a : M ⟶ T.toGrp), IsLeviAbelianization a →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M) (hj : IsMaximalTorus j)
      (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp),
    letI := hm.levi.isAffineHom
    letI := hm.ambient.isAffineHom
    ∃ hg : IsMaximalTorus (j ≫ m),
    ∃ hC : IsGaloisRootSet (characterLattice.galoisRepresentation F K S) (leviComplement K m j),
    let A := CoverDatum.ofRoots hm.levi hj hs
    let C := CoverDatum.ofRootSet hs hC
    let D := CoverDatum.ofRoots hm.ambient hg hs
    let ρ := torusAction F K S
    ∃ (e : (↥(rootFinset K j) ⊕ ↥(leviComplement K m j)) ≃ ↥(rootFinset K (j ≫ m)))
      (Q : CoverDatum F K T ↥(leviOrbitSet K m hj)) (π : AdmissibleSet.Reduction
        C.toAdmissibleSet Q.toAdmissibleSet), A.IsPartition C D e ∧ IsLeviOrbitReduction m hj a C Q π ∧
    let Z := Pullback A.projection C.projection
    ∃ (bmap : Z →ₜ* D.DoubleCover) (lft : C.DoubleCover →ₜ* Q.LeviCover a),
      IsOpenQuotientMap bmap ∧ (∀ z, D.projection (bmap z) = A.projection z.val.1) ∧
      (∀ z, bmap z = 1 ↔ ∃ ε, z.val = (A.inl ε, C.inl ε)) ∧
      (∀ y, Q.leviProjection a (lft y) = leviInclusion j (C.projection y)) ∧
      (∀ ε, lft (C.inl ε) = Q.leviInl a ε) ∧ (∃ β, Q.IsChi β ∧ Q.IsContinuous β) ∧
    ∀ (I : Type v) (J : Type r) [Fintype I] [Fintype J]
      (P : SplitPairing F K S I) (R : SplitPairing F K S J) [P.IsReduced] [R.IsReduced]
      (b : P.Base) (g : R.Base), IsSplitPairingOf j P → IsSplitPairingOf (j ≫ m) R →
    IsLeviCompatibleBase P R b g →
    ∀ {N : Type} [AddCommGroup N] {υ : Representation ℤ (K ≃ₐ[F] K) N}
      (l : Representation.IntertwiningMap ρ υ), Function.Surjective l →
    LinearMap.ker l.toLinearMap = P.corootSpan ℤ →
    ∃ f : Representation.IntertwiningMap υ (torusAction F K T),
      Function.Surjective f ∧ LinearMap.ker f.toLinearMap = Submodule.torsion ℤ N ∧
      (∀ y, f (l y) = torusLatticeHom F K (leviTorusMap j a) y) ∧
    ∀ (L H : MatrixLGroup W) (i : AnalyticDual ρ →* L.dual) (h : L.dual →ₜ* H.dual)
      (jM : SplitDual F K S →* ComplexGL L.n) (jG : SplitDual F K S →* ComplexGL H.n)
      (x : I → Multiplicative ℂ →* ComplexGL L.n) (y : J → Multiplicative ℂ →* ComplexGL H.n)
      (σ : W → ComplexGL L.n) (σG : W → ComplexGL H.n),
    IsPinnedRealization P b q L jM x σ → IsPinnedRealization R g q H jG y σG →
    (∀ z, (i z).val = jM (AnalyticDual.character ρ z)) →
    (∀ z, (h (i z)).val = jG (AnalyticDual.character ρ z)) → Function.Injective h →
    ∀ (X : GroupExtension L.dual L.group W) (O : GroupExtension H.dual H.group W),
    (∀ z, X.inl z = L.includeDual z) → (∀ z, O.inl z = H.includeDual z) →
    (∀ x, X.rightHom x = x.val.2) → (∀ y, O.rightHom y = y.val.2) →
    TopologicalGroup.IsSES O.inl O.rightHom →
    ∀ (Y : DualExtension υ q X), (∀ z, Y.center z = i (analyticPull l z)) →
    (∀ w, (Y.splitting w).val = (σ w, w)) →
    ∀ (k : W → L.dual) (n : C(W, H.group)),
    IsPinnedLift P b q L jM x σ (fun w => (k w).val) →
    IsPinnedLift R g q H jG y σG (fun w => (h (k w)).val * (n w).val.1 * (σG w)⁻¹) →
    (∀ w, O.rightHom (n w) = w) →
    (∀ w d d', Y.splitting w * X.inl d = X.inl d' * Y.splitting w →
      n w * O.inl (h d) = O.inl (h d') * n w) →
    ∀ (U : A.TitsSystem) (V : D.TitsSystem) (B : Q.TitsSystem),
    ∃ (p : A.Gauge) (d : D.Gauge) (c : Q.Gauge),
    A.IsGaugePartition C D e p (π.pullGauge c) d ∧
    let t := adjointCocycle f (B.cocycle c)
    let u := U.cocycle p
    let v := V.cocycle d
    IsLeviSection Y t O h n ∧
    ∃ (uM : weilPullback u q →ₜ* L.group) (vG : weilPullback v q →ₜ* H.group)
      (emb : CoveredLGroup Y t →ₜ* H.group) (torusEmb : weilPullback v q →ₜ* CoveredLGroup Y t),
      IsCanonicalEmbedding U P b q L jM x σ p uM ∧ IsCanonicalEmbedding V R g q H jG y σG d vG ∧
      IsLeviEmbedding Y t O h n emb ∧ IsTorusLeviEmbedding Y t u v uM torusEmb ∧
      (∀ z w, (torusEmb (weilPoint v q z w)).val = X.inl (i z * k w) * Y.splitting w) ∧
      (∀ x, emb (torusEmb x) = vG x) ∧
      ∀ β, Q.IsChi β → Q.IsContinuous β → ∀ Hχ : Q.WeilChoice q,
      let rχ := fun w => Y.center (analyticPull f (Hχ.chiParameter art c β w))
      let L₀ := family S hj.1 hs
      ∃ (θ₀ : GenuineCharacter Q.inl) (θM : GenuineCharacter (Q.leviInl a))
        (C₁ : ∀ p, GenuineCharacter A.inl ≃ ParameterClasses (U.cocycle p) q)
        (C₂ : ∀ d, GenuineCharacter D.inl ≃ ParameterClasses (V.cocycle d) q)
        (τ : L.group ≃ₜ* CoveredLGroup Y t),
        Q.HasChiCharacter β θ₀ ∧ (∀ x, θM.val x = θ₀.val (Q.leviToTorus a x)) ∧
        U.IsCorrespondence q art L₀ C₁ ∧ V.IsCorrespondence q art L₀ C₂ ∧
        (∀ x, (τ x).val = X.inl (rχ (X.rightHom x)) * x) ∧
        (∀ z w, emb (τ (X.inl z * Y.splitting w)) = O.inl (h (z * rχ w)) * n w) ∧
        let prod := fun (δ : GenuineCharacter A.inl) (θ : GenuineCharacter D.inl) =>
          ∀ z, θ.val (bmap z) = δ.val z.val.1 * θM.val (lft z.val.2)
        (∀ δ, ∃! θ, prod δ θ) ∧
        ∀ δ θ (φ : ParameterLift u q) (ψ : ParameterLift v q),
          C₁ p δ = Quot.mk _ φ → C₂ d θ = Quot.mk _ ψ →
          (∃! τ₁, ParameterTwist u q φ τ₁) ∧ (∃! τ₂, ParameterTwist v q ψ τ₂) ∧
          (prod δ θ ↔ ∃ z : AnalyticDual ρ, ∀ w,
            rχ w * i (φ.val w).left = i (z * (ψ.val w).left * (q w • z⁻¹))) ∧
          ∀ τ₁ τ₂, ParameterTwist u q φ τ₁ → ParameterTwist v q ψ τ₂ →
            (prod δ θ ↔ ∃ z : AnalyticDual ρ, ∀ x,
              let a' := inl Y t (i z)
              τ (uM (τ₁ x)) = a' * torusEmb (τ₂ x) * a'⁻¹) ∧
            (prod δ θ ↔ ∃ z : AnalyticDual ρ, ∀ x,
              let b' := O.inl (h (i z))
              emb (τ (uM (τ₁ x))) = b' * vG (τ₂ x) * b'⁻¹)

/-- The twisted Levi character criterion for the three local Weil projections. -/
def LeviLocalCriterionStatement : Prop :=
  (∀ (F : Type) [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F], LeviLocalCriterionAt.{v,r} (nonarchProjection F) (geometricFamily F)) ∧
  LeviLocalCriterionAt.{v,r} MW.realWeilProjection realFamily ∧
  LeviLocalCriterionAt.{v,r} complexProjection complexFamily

end Langlands.Endoscopy.Cover

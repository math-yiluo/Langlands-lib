import Langlands.GroupScheme.Absolute.BorelPointContainmentDensity
import Langlands.GroupScheme.BorelCosetProper

/-! # Twisted conjugation onto a Borel subgroup: dense range implies surjectivity on points

For a closed subgroup `i : B ⟶ H` and an endomorphism `σ` of `H`, the twisted conjugation
morphism `H × B ⟶ H` is `(x, b) ↦ x · i(b) · σ(x)⁻¹`. When `B` is a Borel subgroup of a smooth
connected affine group `H` over an algebraically closed field and `σ` maps `B` into itself,
R. Steinberg (*Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. 80 (1968),
proof of Lemma 7.3, first half) shows that the image of this morphism is closed. This module
proves the consequence used there: if the range is dense, every rational point of `H` is a
twisted conjugate `x · i(b) · σ(x)⁻¹` of a rational point `b` of `B` by a rational point `x`
of `H` (`exists_eq_of_denseRange`).

The argument follows Steinberg: the set of pairs `(y, z)` of a point `y` of `H` and a point `z`
of the flag quotient `Q = H / B` with `y · σ̄(z) = z`, where `σ̄` is the map induced by `σ` on
`Q`, is closed in `H × Q`, and its projection to `H` (the fixing locus) is closed since `Q` is
proper. The fixing locus contains the image of twisted conjugation, hence its closure, and each
of its rational points is a twisted conjugate of a rational point of `B`. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.TwistedConjugation

variable {k : Type u} [Field k]

/-- The twisted conjugation morphism `H × B ⟶ H`, `(x, b) ↦ x · i(b) · σ(x)⁻¹`. -/
def twistedConjugation {H B : GroupScheme (Spec (CommRingCat.of k))} (i : B ⟶ H) (σ : H ⟶ H) :
    H.X ⊗ B.X ⟶ H.X :=
  fst H.X B.X * (snd H.X B.X ≫ i.hom.hom) * (fst H.X B.X ≫ σ.hom.hom)⁻¹

theorem lift_twistedConjugation {H B : GroupScheme (Spec (CommRingCat.of k))} (i : B ⟶ H)
    (σ : H ⟶ H) {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ H.X) (b : T ⟶ B.X) :
    lift x b ≫ twistedConjugation i σ = x * (b ≫ i.hom.hom) * (x ≫ σ.hom.hom)⁻¹ := by
  simp only [twistedConjugation, MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd_assoc,
    lift_fst_assoc]

section Incidence

variable {G : GroupScheme (Spec (CommRingCat.of k))} {Q : Over (Spec (CommRingCat.of k))}
  (φ : G.X ⊗ Q ⟶ Q)

/-- The incidence locus `{(g, y) | φ(g, y) = y}` of `G × Q` for a morphism `φ : G × Q ⟶ Q`, as
a set of points: the preimage of the diagonal under `(g, y) ↦ (φ(g, y), y)`. -/
def incidence : Set (G.X ⊗ Q).left :=
  (lift φ (snd G.X Q)).left ⁻¹' Set.range (lift (𝟙 Q) (𝟙 Q)).left

/-- The set of points `g` of `G` such that `φ(g, y) = y` for some point `y` of `Q`: the
projection of the incidence locus. -/
def fixingLocus : Set G.X.left :=
  (fst G.X Q).left '' incidence φ

theorem isClosed_incidence [IsSeparated Q.hom] : IsClosed (incidence φ) := by
  have h : (lift (𝟙 Q) (𝟙 Q)).left = Limits.pullback.diagonal Q.hom := rfl
  refine IsClosed.preimage (lift φ (snd G.X Q)).left.continuous ?_
  rw [h]
  exact (Limits.pullback.diagonal Q.hom).isClosedEmbedding.isClosed_range

theorem isClosed_fixingLocus [IsProper Q.hom] : IsClosed (fixingLocus φ) := by
  change IsClosed ((Limits.pullback.fst G.X.hom Q.hom) '' incidence φ)
  exact (Limits.pullback.fst G.X.hom Q.hom).isClosedMap _ (isClosed_incidence φ)

/-- A rational point `g` with `φ(g, y) = y` for a rational point `y` lies in the fixing
locus. -/
theorem mem_fixingLocus_of_eq (g : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X)
    (y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Q) (hy : lift g y ≫ φ = y) :
    g.left (IsLocalRing.closedPoint k) ∈ fixingLocus φ := by
  refine ⟨(lift g y).left (IsLocalRing.closedPoint k), ?_, ?_⟩
  · refine ⟨y.left (IsLocalRing.closedPoint k), ?_⟩
    have e : y ≫ lift (𝟙 Q) (𝟙 Q) = lift g y ≫ lift φ (snd G.X Q) := by
      rw [comp_lift, comp_lift, Category.comp_id, lift_snd, hy]
    have e' := congrArg (fun f => f.left (IsLocalRing.closedPoint k)) e
    simpa only [BorelPointContainment.comp_left_apply] using e'
  · have e : lift g y ≫ fst G.X Q = g := lift_fst _ _
    have e' := congrArg (fun f => f.left (IsLocalRing.closedPoint k)) e
    simpa only [BorelPointContainment.comp_left_apply] using e'

/-- A rational point in the fixing locus has a rational point `y` with `φ(g, y) = y`. -/
theorem exists_eq_of_mem_fixingLocus [IsAlgClosed k] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType Q.hom] [IsSeparated Q.hom]
    (g : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X)
    (hg : g.left (IsLocalRing.closedPoint k) ∈ fixingLocus φ) :
    ∃ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Q, lift g y ≫ φ = y := by
  have : LocallyOfFiniteType (G.X ⊗ Q).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  have : JacobsonSpace (G.X ⊗ Q).left := LocallyOfFiniteType.jacobsonSpace (G.X ⊗ Q).hom
  obtain ⟨w₀, hw₀, hw₀g⟩ := hg
  let Z : Set (G.X ⊗ Q).left :=
    incidence φ ∩ (fst G.X Q).left ⁻¹' {g.left (IsLocalRing.closedPoint k)}
  have hZ : IsClosed Z := (isClosed_incidence φ).inter
    ((BorelPointContainment.isClosed_rationalPoint g).preimage (fst G.X Q).left.continuous)
  obtain ⟨w, ⟨hwF, hwg⟩, hwc⟩ := nonempty_inter_closedPoints (Z := Z) ⟨w₀, hw₀, hw₀g⟩
    hZ.isLocallyClosed
  obtain ⟨x, hx⟩ := BorelPointContainment.exists_rationalPoint_of_isClosed w hwc
  have hxg : x ≫ fst G.X Q = g := by
    apply BorelPointContainment.rationalPoint_ext
    rw [BorelPointContainment.comp_left_apply, hx]
    exact hwg
  refine ⟨x ≫ snd G.X Q, ?_⟩
  obtain ⟨v, hv⟩ := hwF
  apply BorelPointContainment.rationalPoint_ext
  have h1 : x ≫ lift φ (snd G.X Q) ≫ fst Q Q = lift g (x ≫ snd G.X Q) ≫ φ := by
    rw [lift_fst, ← hxg, ← comp_lift, lift_fst_snd, Category.comp_id]
  have h2 : x ≫ lift φ (snd G.X Q) ≫ snd Q Q = x ≫ snd G.X Q := by
    rw [lift_snd]
  have e1 := congrArg (fun f => f.left (IsLocalRing.closedPoint k)) h1
  have e2 := congrArg (fun f => f.left (IsLocalRing.closedPoint k)) h2
  simp only [BorelPointContainment.comp_left_apply, hx] at e1 e2
  have e3 : ∀ f : Q ⊗ Q ⟶ Q,
      (lift φ (snd G.X Q) ≫ f).left w = f.left ((lift (𝟙 Q) (𝟙 Q)).left v) := by
    intro f
    rw [hv]
    rfl
  have e4 : ∀ f : Q ⊗ Q ⟶ Q, lift (𝟙 Q) (𝟙 Q) ≫ f = 𝟙 Q →
      f.left ((lift (𝟙 Q) (𝟙 Q)).left v) = v := by
    intro f hf
    change (lift (𝟙 Q) (𝟙 Q) ≫ f).left v = v
    rw [hf]
    rfl
  rw [BorelPointContainment.comp_left_apply (lift g (x ≫ snd G.X Q)) φ, ← e1,
    BorelPointContainment.comp_left_apply x (snd G.X Q), hx, ← e2, e3 (fst Q Q),
    e3 (snd Q Q), e4 _ (lift_fst _ _), e4 _ (lift_snd _ _)]

end Incidence

/-- **Closed image of twisted conjugation.** Let `H` be a smooth connected affine group over an
algebraically closed field, `i : B ⟶ H` a Borel subgroup and `σ` an endomorphism of `H` with
`σ(B) ⊆ B` (witnessed by `f : B ⟶ B` with `f ≫ i = i ≫ σ`). If the twisted conjugation morphism
`(x, b) ↦ x · i(b) · σ(x)⁻¹` has dense range, then every rational point `g` of `H` is
`x · i(b) · σ(x)⁻¹` for rational points `x` of `H` and `b` of `B`. -/
theorem exists_eq_of_denseRange [IsAlgClosed k] {H B : GroupScheme (Spec (CommRingCat.of k))}
    [Smooth H.X.hom] [IsAffineHom H.X.hom] [ConnectedSpace H.X.left]
    {i : B ⟶ H} (hi : IsBorelSubgroup i) (σ : H ⟶ H) (f : B ⟶ B) (hf : f ≫ i = i ≫ σ)
    (hdense : DenseRange (twistedConjugation i σ).left)
    (g : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ H.X) :
    ∃ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ H.X)
      (b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ B.X),
      x * (b ≫ i.hom.hom) * (x ≫ σ.hom.hom)⁻¹ = g := by
  obtain ⟨Q, q, hsep, hft, hqc, hsmooth, hsurj, hqqc, hfib⟩ :=
    smoothSubgroupQuotientExistence k H B i hi.isClosedSubgroup hi.smooth
  have := hsmooth
  have := hsurj
  have := hqqc
  have := hsep
  have := hft
  have : IsProper Q.hom := isProper_of_borel_coset i hi q (fun T x y h => (hfib T x y).2 h)
  -- `σ` descends to the flag quotient since it maps `B` into itself.
  obtain ⟨σbar, hσbar⟩ := ParabolicQuotient.exists_factor i q (σ.hom.hom ≫ q)
    (fun T x y h => (hfib T x y).1 h)
    (fun T x y h => by
      obtain ⟨b, hb⟩ := SubgroupFunctor.mem_range.1 h
      rw [← Category.assoc, ← Category.assoc]
      apply (hfib T _ _).2
      apply SubgroupFunctor.mem_range.2
      refine ⟨b ≫ f.hom.hom, ?_⟩
      have e : (b ≫ f.hom.hom) ≫ i.hom.hom = (b ≫ i.hom.hom) ≫ σ.hom.hom := by
        rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hf]
      rw [e, hb, MonObj.mul_comp, GrpObj.inv_comp])
  let a := Dynamic.flagQuotientSchemeAction H (SubgroupFunctor.range i) q hfib
  have hact : ∀ (T : Over (Spec (CommRingCat.of k))) (g h : T ⟶ H.X),
      a.act g (h ≫ q) = (g * h) ≫ q :=
    fun T g h => Dynamic.flagQuotientSchemeAction_act_lift H (SubgroupFunctor.range i) q hfib g h
  -- The twisted action `(y, z) ↦ y · σ̄(z)` on the flag quotient.
  let φ : H.X ⊗ Q ⟶ Q := lift (fst H.X Q) (snd H.X Q ≫ σbar) ≫ a.hom
  have hφ : ∀ {T : Over (Spec (CommRingCat.of k))} (y x : T ⟶ H.X),
      lift y (x ≫ q) ≫ φ = (y * (x ≫ σ.hom.hom)) ≫ q := by
    intro T y x
    have e : lift y (x ≫ q) ≫ φ = a.act y ((x ≫ σ.hom.hom) ≫ q) := by
      change lift y (x ≫ q) ≫ lift (fst H.X Q) (snd H.X Q ≫ σbar) ≫ a.hom =
        lift y ((x ≫ σ.hom.hom) ≫ q) ≫ a.hom
      rw [← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, Category.assoc, hσbar]
      simp only [Category.assoc]
    rw [e, hact]
  have : LocallyOfFiniteType B.X.hom := by
    have := hi.smooth
    infer_instance
  have : LocallyOfFiniteType (H.X ⊗ B.X).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  have : JacobsonSpace (H.X ⊗ B.X).left := LocallyOfFiniteType.jacobsonSpace (H.X ⊗ B.X).hom
  have hsub : closedPoints (H.X ⊗ B.X).left ⊆
      (twistedConjugation i σ).left ⁻¹' fixingLocus φ := by
    intro w hw
    obtain ⟨z, hz⟩ := BorelPointContainment.exists_rationalPoint_of_isClosed w hw
    have hmem := mem_fixingLocus_of_eq φ (z ≫ twistedConjugation i σ)
      ((z ≫ fst H.X B.X) ≫ q) (by
        rw [hφ]
        symm
        apply (hfib _ _ _).2
        apply SubgroupFunctor.mem_range.2
        refine ⟨z ≫ snd H.X B.X, ?_⟩
        have e : z ≫ twistedConjugation i σ = (z ≫ fst H.X B.X) *
            ((z ≫ snd H.X B.X) ≫ i.hom.hom) * ((z ≫ fst H.X B.X) ≫ σ.hom.hom)⁻¹ := by
          simp only [twistedConjugation, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
        rw [e]
        group)
    rwa [BorelPointContainment.comp_left_apply, hz] at hmem
  have hC : IsClosed ((twistedConjugation i σ).left ⁻¹' fixingLocus φ) :=
    (isClosed_fixingLocus φ).preimage (twistedConjugation i σ).left.continuous
  have huniv : (twistedConjugation i σ).left ⁻¹' fixingLocus φ = Set.univ := by
    rw [← Set.univ_subset_iff, ← closure_closedPoints]
    exact hC.closure_subset_iff.2 hsub
  have hrange : Set.range (twistedConjugation i σ).left ⊆ fixingLocus φ := by
    rintro _ ⟨w, rfl⟩
    exact Set.eq_univ_iff_forall.1 huniv w
  have hF : fixingLocus φ = Set.univ := by
    rw [← Set.univ_subset_iff, ← hdense.closure_range]
    exact (isClosed_fixingLocus φ).closure_subset_iff.2 hrange
  obtain ⟨y, hy⟩ := exists_eq_of_mem_fixingLocus φ g (hF ▸ Set.mem_univ _)
  obtain ⟨m₀, hm₀⟩ := Langlands.exists_point_lift_of_locallyOfFiniteType_surjective q.left y.left
  have hmS : m₀ ≫ H.X.hom = 𝟙 (Spec (CommRingCat.of k)) := by
    rw [← Over.w q, ← Category.assoc, hm₀]
    exact Over.w y
  let x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ H.X := Over.homMk m₀ hmS
  have hx : x ≫ q = y := Over.OverMorphism.ext hm₀
  rw [← hx, hφ] at hy
  obtain ⟨b, hb⟩ := SubgroupFunctor.mem_range.1 ((hfib _ x (g * (x ≫ σ.hom.hom))).1 hy.symm)
  refine ⟨x, b, ?_⟩
  rw [hb]
  group

end Langlands.GroupScheme.TwistedConjugation

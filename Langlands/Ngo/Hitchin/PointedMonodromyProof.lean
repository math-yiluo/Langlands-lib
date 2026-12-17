import Langlands.Ngo.Hitchin.PointedMonodromy
import Langlands.Ngo.Hitchin.MarkedSplitCameralProof
import Langlands.Ngo.Hitchin.PointedSplitNormalizationProof
import Langlands.Ngo.Hitchin.SplitCameralPairProof
import Langlands.AlgebraicGeometry.StratifiedMonodromyProof

/-! # Monotone geometric monodromy on the pointed base -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.Topology

universe u v w

namespace Langlands.AlgebraicGeometry.RadicialStratification

variable {N A : Scheme.{u}} {p : N ⟶ A} (R : RadicialStratification p)

include R in
/-- Geometric points lift over the stratum containing their image. -/
theorem lift_geometricPoint {K : Type u} [Field K] [IsAlgClosed K]
    (z : Spec (CommRingCat.of K) ⟶ A) : ∃ s, s ≫ p = z := by
  let i := R.strata.label (z (IsLocalRing.closedPoint K))
  have := R.immersion i
  obtain ⟨w, hw⟩ := AlgebraicSpace.OrbitStratumActionRestriction.exists_lift_of_isImmersion
    (R.inclusion i) z (by
      rw [R.range_eq i]
      rintro _ ⟨x, rfl⟩
      rw [show x = IsLocalRing.closedPoint K from Subsingleton.elim (α := PrimeSpectrum K) _ _]
      exact rfl)
  have := R.finite i
  have := R.surjective i
  let f := pullback.snd p (R.inclusion i)
  let b := pullback.snd f w
  have hb : Function.Injective b :=
    (R.radicial i).universally_injective _ _ _ (IsPullback.of_hasPullback f w).flip
  obtain ⟨y, -⟩ := b.surjective (IsLocalRing.closedPoint K)
  have hy : IsClosed ({y} : Set ↥(pullback f w)) := by
    have h : ({y} : Set ↥(pullback f w)) = Set.univ :=
      Set.eq_univ_of_forall fun x => show x = y from
        hb (Subsingleton.elim (α := PrimeSpectrum K) _ _)
    rw [h]
    exact isClosed_univ
  refine ⟨pointOfClosedPoint b y hy ≫ pullback.fst f w ≫ pullback.fst p (R.inclusion i), ?_⟩
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (pullback.fst f w),
    show pullback.fst f w ≫ pullback.snd p (R.inclusion i) = b ≫ w from pullback.condition,
    Category.assoc, ← Category.assoc, pointOfClosedPoint_comp, Category.id_comp, hw]

/-- Choosing a closed point downstairs and lifting it only uses local finite type
of the base over the algebraically closed ground field. -/
theorem lift_representative {k : Type u} [Field k] [IsAlgClosed k]
    (a : A ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType a] (i : R.strata.Index) :
    ∃ s : Spec (CommRingCat.of k) ⟶ N, s ≫ p ≫ a = 𝟙 _ ∧
      R.strata.label ((s ≫ p) (IsLocalRing.closedPoint k)) = i := by
  have : JacobsonSpace A := LocallyOfFiniteType.jacobsonSpace a
  obtain ⟨x, hx, hcl⟩ := nonempty_inter_closedPoints (R.strata.irreducible i).nonempty
    (R.strata.locallyClosed i)
  change IsClosed {x} at hcl
  obtain ⟨s, hs⟩ := R.lift_geometricPoint (pointOfClosedPoint a x hcl)
  refine ⟨s, ?_⟩
  rw [← Category.assoc, hs, pointOfClosedPoint_comp]
  exact ⟨rfl, (congrArg R.strata.label
    (pointOfClosedPoint_apply a x hcl (IsLocalRing.closedPoint k))).trans hx⟩

end Langlands.AlgebraicGeometry.RadicialStratification

namespace Langlands.Ngo.Hitchin

variable {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}

/-- The deck action of a splitting cover is free on geometric points. -/
theorem DeckSections.IsSplitting.free {S : Scheme.{u}} {P : Over S}
    {H : GroupScheme S} {F : DeckSections P H φ} (hF : F.IsSplitting)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (q : Spec (CommRingCat.of Ω) ⟶ P.left) (d : D)
    (hq : q ≫ (F.deck d).asIso.hom.left = q) : d = 1 := by
  let z : Over.mk (q ≫ P.hom) ⟶ P := Over.homMk q rfl
  refine ((hF Ω _).1 z z).unique ?_ (by simp)
  exact Over.OverMorphism.ext hq.symm

section Geometric

variable {B : Scheme.{u}} {X : Over B} {T C : Over X.left} {π : T ⟶ C}
    {H : GroupScheme X.left} {P : Over X.left} {F : DeckSections P H φ}
    {ρ : SchemeAction H T} {hπ : ρ.IsInvariant π}
    {K : Type u} [Field K] {uK : Spec (CommRingCat.of K) ⟶ B}
    {a : Parameter X C (Over.mk uK)} {t : Spec (CommRingCat.of K) ⟶ T.left}
    {r : Spec (CommRingCat.of K) ⟶ P.left}
    {L L' : Subgroup (SemidirectProduct W D φ) × Subgroup (SemidirectProduct W D φ)}

/-- Two pairs can be computed on the same normalization at the same mark. -/
theorem IsSplitCameralPair.unique (h : IsSplitCameralPair X π F ρ hπ a t r L)
    (h' : IsSplitCameralPair X π F ρ hπ a t r L') : L = L' := by
  have := h.1
  have := h.2.1
  obtain ⟨Z, ν, hν⟩ := h.2.2.1
  obtain ⟨b, hb⟩ := (h.2.2.2 Z ν hν).1.exists
  exact (IsSplitCameralPair.normalized_eq X π F ρ hπ a t r L h ν hν b hb normalizationAction).symm.trans
    (IsSplitCameralPair.normalized_eq X π F ρ hπ a t r L' h' ν hν b hb normalizationAction)

/-- The geometric inertia subgroup is normal in the component stabilizer and
lies in the kernel of the deck projection. -/
theorem IsSplitCameralPair.inertia (h : IsSplitCameralPair X π F ρ hπ a t r L)
    (hF : F.IsSplitting) :
    L.1 ≤ L.2 ∧ (L.1.subgroupOf L.2).Normal ∧
      L.1 ≤ (SemidirectProduct.rightHom : SemidirectProduct W D φ →* D).ker := by
  have := h.1
  have := h.2.1
  obtain ⟨Z, ν, hν⟩ := h.2.2.1
  obtain ⟨b, hb⟩ := (h.2.2.2 Z ν hν).1.exists
  rw [← IsSplitCameralPair.normalized_eq X π F ρ hπ a t r L h ν hν b hb normalizationAction]
  let m := b (IsLocalRing.closedPoint K)
  let τ := splitCameralAction X a π F ρ hπ
  refine ⟨normalizedMonodromyPair_le ν hν τ normalizationAction m, ?_, ?_⟩
  · exact (componentMonodromyStatement (SemidirectProduct W D φ)).1 Z
      (underlyingAction (normalizedAction ν hν τ normalizationAction)) m
  · exact normalizedMonodromyPair_inertia_le (F.pullback (family X (Over.mk uK)).hom)
      (cameralAction X a ρ π hπ) ν hν normalizationAction m (hF.pullback _).free

end Geometric

section Mark

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {T C : Over X.left} {π : T ⟶ C}
    {P : Over X.left} {a : Parameter X C A}

/-- Restricting a marked section to a test point restricts both coordinates. -/
theorem IsSplitMark.comp {R S : Scheme.{u}} {s : R ⟶ A.left} {t : R ⟶ T.left}
    {r : R ⟶ P.left} {b : R ⟶ (splitCameralCover X P π a).left}
    (hb : IsSplitMark X a π s t r b) (f : S ⟶ R) :
    IsSplitMark X a π (f ≫ s) (f ≫ t) (f ≫ r) (f ≫ b) := by
  unfold IsSplitMark
  simp only [Category.assoc, hb.1, hb.2.1, hb.2.2, and_self]

private theorem regular_toral_lift (rs : C.left.Opens) (x : Over.mk (𝟙 B) ⟶ X)
    {R : Scheme.{u}} (z : R ⟶ (pointedSpace X rs a π x).left) :
    Set.range ((z ≫ pointedToralLift X rs a π x) ≫ π.left) ⊆ (rs : Set C.left) := by
  obtain ⟨he, hreg⟩ := MarkedSplitCameralProof.pointed_value X rs a π x
  rw [Category.assoc, he]
  rintro _ ⟨y, rfl⟩
  exact hreg ⟨z y, rfl⟩

end Mark

private theorem pointed_finiteType {k : Type u} [Field k] (X A : Over (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType A.hom] [QuasiCompact A.hom] {T C : Over X.left} (π : T ⟶ C)
    [IsFinite π.left] (rs : C.left.Opens) (a : Parameter X C A) (x : Over.mk (𝟙 _) ⟶ X) :
    LocallyOfFiniteType (pointedSpace X rs a π x).hom ∧
      QuasiCompact (pointedSpace X rs a π x).hom := by
  have : IsNoetherian A.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian A.hom
      __ := QuasiCompact.compactSpace_of_compactSpace A.hom }
  let m := fixedMark X x A
  let U := regularAt X rs a m
  have : IsFinite (pointedBase X rs a π m).hom :=
    inferInstanceAs (IsFinite (pullback.snd (cameralCover X π a).hom (regularMark X rs a m)))
  have : TopologicalSpace.NoetherianSpace U.toScheme :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (U : Set A.left))
  change LocallyOfFiniteType (((pointedBase X rs a π m).hom ≫ U.ι) ≫ A.hom) ∧
    QuasiCompact (((pointedBase X rs a π m).hom ≫ U.ι) ≫ A.hom)
  exact ⟨inferInstance, inferInstance⟩

open Langlands.AlgebraicGeometry.StratifiedMonodromy in
/-- Apply the constancy and specialization results using representatives lifted
from the base, with no global finite type hypothesis on the normalization parameter. -/
private theorem stratified_labels
    {k : Type u} [Field k] [IsAlgClosed k] {X A Y N : Scheme.{u}}
    {x : X ⟶ Spec (CommRingCat.of k)} [SmoothOfRelativeDimension 1 x]
    [GeometricallyConnected x] (hX : StacksIsProjective x)
    {a : A ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType a] [QuasiCompact a]
    {q : Y ⟶ pullback a x} [IsFinite q] [Flat q] [Surjective q]
    {G : Type v} [Group G] [Finite G] (J : MarkedCoverFamily q G)
    {p : N ⟶ A} (R : RadicialStratification p)
    {τ : G →* Aut (Over.mk (q ≫ pullback.fst a x))} (hτ : J.parameterAction = τ)
    (E : EquivariantNormalizationFamily τ p) :
    ∃ (b : N ⟶ E.family.Z) (hb : b ≫ E.family.proj = 𝟙 N), b ≫ E.family.toFamily = p ≫ J.mark ∧
      ∃ L : R.strata.Index → Subgroup G × Subgroup G, Monotone L ∧
        (∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ N),
          fiberMonodromyPair E.family.proj E.action b hb s =
            L (R.strata.label ((s ≫ p) (IsLocalRing.closedPoint K)))) ∧
        ∀ Q, IsClosed {z | L (R.strata.label z) ≤ Q} ∧
          IsLocallyClosed {z | L (R.strata.label z) = Q} := by
  subst τ
  obtain ⟨b, hb⟩ := (existsUnique_lift J E hX).exists
  obtain ⟨L, hL⟩ := constant_pair normalizationMonodromy.{u,v} J R E
    (fun _ _ _ sq => reduced_family J hX sq) b hb
  have hm : Monotone L := by
    intro i j hij
    obtain ⟨s, hs, hi⟩ := R.lift_representative a i
    obtain ⟨s', hs', hj⟩ := R.lift_representative a j
    rw [← hi, ← hj, ← hL k s, ← hL k s']
    exact pair_mono J E etaleInertiaTest.{u,v} hX R hb hs hs' (by rwa [hi, hj])
  exact ⟨b, hb.1, hb.2, L, hm, hL, R.strata.monotone_loci hm⟩

set_option maxHeartbeats 1200000 in
/-- The geometric inertia and stabilizer pairs give unique monotone labels
on every radicial stratification of the pointed normalization parameter. -/
theorem pointedMonodromy : PointedMonodromyStatement.{u,v,w} := by
  intro k _ _ X _ _ hX A _ _ T C π _ _ _ rs _ H _ _ ρ hπ hρ W _ _ D _ _ φ P _ _ _ F hF hw
    a x r hr N p M _ R
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let S := pointedSpace X rs a π x
  let c := pointedParameter X rs a π x
  let g := (pointedNormalization X rs a π (fixedMark X x A) p).hom
  have : Finite (SemidirectProduct W D φ) := Finite.of_equiv (W × D) SemidirectProduct.equivProd.symm
  obtain ⟨hSft, hSqc⟩ := pointed_finiteType X A π rs a x
  obtain ⟨hfin, hflat, hsurj, -, J, hJ, -, -, hmark⟩ :=
    markedSplitCameral k X A T C π rs H ρ hπ hρ W D φ P F hF hw a x r hr
  obtain ⟨_, -, -, hnorm⟩ := pointedSplitNormalization k X hX A T C π rs H ρ hπ W D φ P F a x
  obtain ⟨hred, E, -⟩ := hnorm N p M
  have hτ : J.parameterAction = splitParameterAction X c π F ρ hπ := by
    unfold MarkedCoverFamily.parameterAction
    rw [hJ]
    rfl
  obtain ⟨b, hb, hlift, L, hmono, hL, hloci⟩ := stratified_labels hX J R hτ E
  have geom (K : Type u) [Field K] [IsAlgClosed K] (uK : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
      (z : Over.mk uK ⟶ S) :
      IsSplitCameralPair X π F ρ hπ ((Over.pullback X.hom).map z ≫ c)
        (z.left ≫ pointedToralLift X rs a π x) (uK ≫ r)
        (L (R.strata.label (z.left (IsLocalRing.closedPoint K)))) := by
    obtain ⟨s, hs⟩ := R.lift_geometricPoint z.left
    change s ≫ g = z.left at hs
    have he := hL K s
    change fiberMonodromyPair E.family.proj E.action b hb s =
      L (R.strata.label ((s ≫ g) (IsLocalRing.closedPoint K))) at he
    rw [hs] at he
    rw [← he]
    apply splitCameralPair _ X S T C π rs H ρ hπ W D φ P F c _ g hred E b hb K uK s z hs
    · exact regular_toral_lift rs x z.left
    · rw [hlift, ← Category.assoc s, hs]
      have hz := hmark.comp z.left
      rw [Category.comp_id, ← Category.assoc z.left S.hom r, Over.w z] at hz
      exact hz
  have rep (i : R.strata.Index) : ∃ z : Over.mk (𝟙 _) ⟶ S,
      R.strata.label (z.left (IsLocalRing.closedPoint k)) = i := by
    obtain ⟨s, hs, hsi⟩ := R.lift_representative S.hom i
    exact ⟨Over.homMk (s ≫ g) (by rw [Category.assoc]; exact hs), hsi⟩
  have inertia (i : R.strata.Index) : (L i).1 ≤ (L i).2 ∧ ((L i).1.subgroupOf (L i).2).Normal ∧
      (L i).1 ≤ (SemidirectProduct.rightHom : SemidirectProduct W D φ →* D).ker := by
    obtain ⟨z, hz⟩ := rep i
    rw [← hz]
    exact (geom k (𝟙 _) z).inertia hF
  refine ⟨L, ⟨geom, fun i => (inertia i).1, fun i => (inertia i).2.1, fun i => (inertia i).2.2,
    hmono, fun Q => (hloci Q).1, fun Q => (hloci Q).2⟩, ?_⟩
  intro L' hL'
  funext i
  obtain ⟨z, hz⟩ := rep i
  rw [← hz]
  exact (hL'.geometric k (𝟙 _) z).unique (geom k (𝟙 _) z)

end Langlands.Ngo.Hitchin

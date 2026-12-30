import Langlands.Ngo.Nonstandard.BoundedPointedChart

/-! # Shrinking a pointed chart around a point -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z g c
open AlgebraicGeometry CategoryTheory ProEtale
open AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable {ℓ : ℕ} [Fact ℓ.Prime] {I U X : Scheme.{u}}

/-- Geometric pullback of bounded constructible complexes in two stages. -/
def chartPullComp (ℓ : ℕ) [Fact ℓ.Prime] (a : I ⟶ U) (p : U ⟶ X) :
    pull ℓ (a ≫ p) ≅ pull ℓ p ⋙ pull ℓ a :=
  let J := (boundedConstructible (coeff ℓ I)).ι
  ((Functor.whiskeringRight (Db ℓ X) _ _).obj J).preimageIso
    (Functor.isoWhiskerLeft (boundedConstructible (coeff ℓ X)).ι
      (leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) a p))

theorem chartPreservesComp {a : I ⟶ U} {p : U ⟶ X}
    (ha : PreservesHeart ℓ a) (hp : PreservesHeart ℓ p) : PreservesHeart ℓ (a ≫ p) := by
  intro K
  let e := ((chartPullComp ℓ a p).app K.obj).symm
  have h := ha ((restrictHeart ℓ p hp).obj K)
  exact ⟨(le ℓ I 0).prop_of_iso e h.1, (ge ℓ I 0).prop_of_iso e h.2⟩

/-- Comparison of the restricted perverse objects. -/
def chartRestrictComp {a : I ⟶ U} {p : U ⟶ X} (ha : PreservesHeart ℓ a)
    (hp : PreservesHeart ℓ p) (K : Heart ℓ X) :
    (restrictHeart ℓ (a ≫ p) (chartPreservesComp ha hp)).obj K ≅
      (restrictHeart ℓ a ha).obj ((restrictHeart ℓ p hp).obj K) :=
  ObjectProperty.isoMk _ ((chartPullComp ℓ a p).app K.obj)

theorem PresentsInvariants.of_iso {C : Type*} [Category* C] {J : Type*} {Y B B' : C}
    {a : J → (Y ⟶ Y)} (h : PresentsInvariants a B) (e : B' ≅ B) : PresentsInvariants a B' := by
  obtain ⟨i, _, fix, lift⟩ := h
  refine ⟨e.hom ≫ i, inferInstance, fun t => by rw [Category.assoc, fix], ?_⟩
  intro T f hf
  obtain ⟨u, hu⟩ := lift T f hf
  exact ⟨u ≫ e.inv, by rw [Category.assoc, e.inv_hom_id_assoc, hu]⟩

section
variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    {M : Type u} [AddCommGroup M] [Module.Finite ℤ M] {n : ℕ} [NeZero n]
    {N : Y.hom.geometricFiber → AddSubgroup M} {D : PointedAction ℓ Y N}
    {r : HasComponentReduction n N} {j : U ⟶ (geometricFiberOver Y).left}
    {d : ℕ} {T : Db ℓ (geometricFiberOver Y).left}
    {ω : CondensedQbarPairing ℓ (geometricFiberOver Y).left
      ((ordinary ℓ (geometricFiberOver Y).left (-1)).obj T)}

private local instance : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

/-- Only the loci tested by the ambient fibres and by the pairs of supports change. -/
theorem PointedAction.HasLiftedCaps.shrink (h : D.HasLiftedCaps r j d ω) (a : I ⟶ U) :
    D.HasLiftedCaps r (a ≫ j) d ω := by
  obtain ⟨Z, _, _, _, dim, _, f, _, pushable, ι, s, cut, bound, dimS, filtered, split, emb,
    σ, tr, L, c, top, hl, alt, fibers, lifts, cols⟩ := h
  have sub : Set.range (a ≫ j).base ⊆ Set.range j.base := by
    rintro _ ⟨i, rfl⟩
    exact ⟨a i, rfl⟩
  refine ⟨Z, inferInstance, inferInstance, inferInstance, dim, inferInstance, f, inferInstance,
    pushable, ι, s, cut, bound, dimS, filtered, split, emb, σ, tr, L, c, top, hl, alt,
    fun y hy => fibers y (sub hy), lifts, ?_⟩
  intro C q comm real
  have inc : meetingSupports cut C (a ≫ j) ⊆ meetingSupports cut C j := by
    rintro W ⟨occ, y, hy, h'⟩
    exact ⟨occ, y, hy, sub h'⟩
  intro i t lt
  exact cols C q comm real ⟨i.val, inc i.property⟩ ⟨t.val, inc t.property⟩ lt

/-- The same lattice part, restricted further along an open immersion. -/
theorem PointedAction.IsOpenLatticePart.shrink [IsOpenImmersion j]
    {hj : PreservesHeart ℓ j} {V : ℤ → Heart ℓ U} (part : D.IsOpenLatticePart j hj V)
    (red : HasComponentReduction n N) {e : M ≃+ M} (fr : D.LatticeFrobenius e)
    {a : I ⟶ U} [IsOpenImmersion a] (ha : PreservesHeart ℓ a) :
    D.IsOpenLatticePart (a ≫ j) (chartPreservesComp ha hj)
      (fun i => (restrictHeart ℓ a ha).obj (V i)) := by
  obtain ⟨B, hB⟩ := D.exists_stable red fr
  intro i
  have stable := (D.stable_iff red B).mp hB i
  obtain ⟨f⟩ := (part i).iso (stable.openPart j hj)
  exact (stable.openPart (a ≫ j) (chartPreservesComp ha hj)).of_iso
    ((restrictHeart ℓ a ha).mapIso f ≪≫ (chartRestrictComp ha hj _).symm)
end

section
variable {k : Type u} [Field k] {Y : Over (Spec (.of k))}
    [SmoothOfRelativeDimension 1 Y.hom] {ι : Type v} [Finite ι] {M : Type u} {N : Type z}
    [AddCommGroup M] [AddCommGroup N] {R : RootDatum ι M N}
    {Θ : Type w} [Group Θ] {ρ : EtaleRightTorsor Y.left Θ} {act : Θ →* R.Aut}
    {B : ToralTwist Y.hom ρ act} {δ : ToralDilation k R} {E : B.Dilation δ}
    {D : LineBundle Y.left} {A : Over (Spec (.of k))} {t : Parameter Y (E.twistedBase D) A}

private local instance : Smooth Y.hom := SmoothOfRelativeDimension.smooth 1 Y.hom

/-- The family on the smaller chart need only agree up to isomorphism
with the restriction of the original family. -/
theorem HasPointedPicardData.shrink {Q : Scheme.{u}}
    {p : Q ⟶ (regularBase Y (E.twistedRegular D) t).left}
    {q : U ⟶ Q} {V : ℤ → Heart ℓ U} (h : HasPointedPicardData.{u,v,w,z,g,c} E D t p q V)
    {a : I ⟶ U} [IsOpenImmersion a] (ha : PreservesHeart ℓ a) {W : ℤ → Heart ℓ I}
    (iso : ∀ i, W i ≅ (restrictHeart ℓ a ha).obj (V i)) :
    HasPointedPicardData.{u,v,w,z,g,c} E D t p (a ≫ q) W := by
  obtain ⟨k', _, _, _, Z, _, _, _, _, j, _, hj, b, flat, eq, L, _, _, _, G, _, _, π, K, _, _, _,
    W₀, S, F, hF, hani, H, e, d, T, ω, J₀, fr, part, models, caps⟩ := h
  let : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let red := (componentReductions π W₀ S F hF hani).2.2
  refine ⟨k', inferInstance, inferInstance, inferInstance, Z, inferInstance, inferInstance,
    inferInstance, inferInstance, a ≫ j, inferInstance, chartPreservesComp ha hj, b, flat,
    by rw [Category.assoc, eq], L, inferInstance, inferInstance, inferInstance, G, inferInstance,
    inferInstance, π, K, inferInstance, inferInstance, inferInstance, W₀, S, F, hF, hani, H,
    e, d, T, ω, J₀, fr, fun i => (part.shrink red fr ha i).of_iso (iso i), ?_, caps.shrink a⟩
  rintro _ ⟨y, rfl⟩
  exact models _ ⟨a y, rfl⟩
end

end Langlands.Ngo.Nonstandard

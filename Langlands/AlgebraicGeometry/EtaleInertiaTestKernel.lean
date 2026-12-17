import Langlands.AlgebraicGeometry.EtaleInertiaTest
import Langlands.AlgebraicGeometry.ComponentMonodromyFundamentalGroup
import Langlands.AlgebraicGeometry.FiniteEtale.ConnectedCoverFiber
import Langlands.AlgebraicGeometry.PointedConnectedComponentGeometry
import Langlands.AlgebraicGeometry.TraitModelGeometry

/-! # Pointed étale tests and the kernel orbit -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped PreGaloisCategory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.AlgebraicGeometry

open FiniteEtale

namespace EtaleInertiaTest

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {X U C E : Scheme.{u}}

/-- For a fixed finite étale cover of `U`, a single pointed cover of `X` cuts out
exactly the kernel orbit of a given lift. -/
theorem exists_cover_for_kernel_orbit [ConnectedSpace X] [IsLocallyNoetherian X]
    (j : U ⟶ X) (s : Spec (.of Ω) ⟶ U) (Y : Cover U) (p : Fiber s Y) :
    let α := fundamentalGroupMap j s (s ≫ j) rfl (geometricFiberFinite s)
      (geometricFiberFinite (s ≫ j))
    ∃ (Z : Cover X) (e : Fiber (s ≫ j) Z),
      ∀ σ, α σ • e = e → ∃ τ ∈ α.ker, τ • p = σ • p := by
  intro α
  let good : Set (Fiber s Y) := {q | ∃ τ ∈ α.ker, τ • p = q}
  let bad := (fun σ : FundamentalGroup s (geometricFiberFinite s) => σ • p) ⁻¹' goodᶜ
  have hb : IsClosed bad := (isClosed_discrete _).preimage
    (continuous_evaluation s (geometricFiberFinite s) Y p)
  have ha : Continuous α := continuous_fundamentalGroupMap ..
  have ho := (hb.isCompact.image ha).isClosed.isOpen_compl
  have h1 : 1 ∈ (α '' bad)ᶜ := by
    rintro ⟨σ, hσ, h⟩
    exact hσ ⟨σ, h, rfl⟩
  let hG := geometricGaloisFiberFunctor (s ≫ j) (geometricFiberFinite _)
  let _ : GaloisCategory (Cover X) := Classical.choose hG
  let F := fiberFunctor (s ≫ j) (geometricFiberFinite _)
  let _ : PreGaloisCategory.FiberFunctor F := Classical.choose_spec hG
  obtain ⟨Z, -, hZ⟩ := (PreGaloisCategory.nhds_one_has_basis_stabilizers F).mem_iff.mp
    (ho.mem_nhds h1)
  refine ⟨Z.obj, Z.pt, fun σ hσ => ?_⟩
  by_contra h
  exact hZ (show α σ ∈ MulAction.stabilizer (Aut F) Z.pt from hσ) ⟨σ, h, rfl⟩

/-- An open immersion into a locally Noetherian scheme with domain stalks
reflects the relation of lying on the same connected component. -/
theorem mem_component_of_open [IsLocallyNoetherian C] (i : U ⟶ C) [IsOpenImmersion i]
    (h : ∀ c : C, IsDomain (C.presheaf.stalk c)) (a b : U)
    (hab : i b ∈ connectedComponent (i a)) : b ∈ connectedComponent a := by
  have hir := (EtaleNormalLocallyIrreducible.isIrreducible_connectedComponent_and_isOpen
    (TraitModel.isLocallyPreirreducible_of_stalk_isDomain h) (i a)).1
  have hp := (hir.2.preimage i.isOpenEmbedding).isPreconnected
  exact hp.subset_connectedComponent (show i a ∈ connectedComponent (i a) from mem_connectedComponent) hab

omit [IsAlgClosed Ω] in
/-- A fibre element over the marked point factors through a clopen subcover
if its underlying point lies in that open. -/
private theorem lift_to_open (s : Spec (.of Ω) ⟶ U) (Y : Cover U)
    (V : Y.obj.left.Opens) [IsClosedImmersion V.ι] (p : Fiber s Y)
    (h : p.left (IsLocalRing.closedPoint Ω) ∈ V) :
    ∃ q : Fiber s (cover (V.ι ≫ Y.obj.hom)), q.left ≫ V.ι = p.left := by
  have hr : Set.range p.left ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    have ht : t = IsLocalRing.closedPoint Ω :=
      Subsingleton.elim (α := ↥(Spec (.of Ω))) _ _
    rw [ht]; exact h
  let l := IsOpenImmersion.lift V.ι p.left hr
  have hl : l ≫ V.ι = p.left := IsOpenImmersion.lift_fac ..
  refine ⟨Over.homMk l ?_, hl⟩
  change l ≫ V.ι ≫ Y.obj.hom = s
  rw [← Category.assoc, hl]
  exact Over.w p

/-- The monodromy orbit on a finite étale fibre consists precisely of the
lifts into the same connected component. -/
theorem orbit_iff [ConnectedSpace U] [IsLocallyNoetherian U] (s : Spec (.of Ω) ⟶ U)
    (Y : Cover U) (p q : Fiber s Y) :
    (∃ σ : FundamentalGroup s (geometricFiberFinite s), σ • p = q) ↔
      q.left (IsLocalRing.closedPoint Ω) ∈ connectedComponent (p.left (IsLocalRing.closedPoint Ω)) := by
  have : IsLocallyNoetherian Y.obj.left := LocallyOfFiniteType.isLocallyNoetherian Y.obj.hom
  let V := connectedComponentOpen Y.obj.left (p.left (IsLocalRing.closedPoint Ω))
  have : IsClosedImmersion V.ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]; exact isClosed_connectedComponent)
  let Z := cover (V.ι ≫ Y.obj.hom)
  let i : Z ⟶ Y := ObjectProperty.homMk (Over.homMk V.ι)
  obtain ⟨p', hp⟩ := lift_to_open s Y V p mem_connectedComponent
  have hp' : p' ≫ i.hom = p := Over.OverMorphism.ext hp
  constructor
  · rintro ⟨σ, rfl⟩
    have he : σ • p = (σ • p') ≫ i.hom := by
      rw [← smul_naturality, hp']
    rw [he]
    exact ((σ • p').left (IsLocalRing.closedPoint Ω)).property
  · intro hq
    obtain ⟨q', hq'⟩ := lift_to_open s Y V q hq
    have : ConnectedSpace Z.obj.left := connectedSpace_connectedComponentOpen _ _
    obtain ⟨σ, hσ⟩ := exists_smul_eq_of_connectedSpace s (geometricFiberFinite s) Z p' q'
    refine ⟨σ, ?_⟩
    rw [← hp', smul_naturality, hσ]
    exact Over.OverMorphism.ext hq'

variable {G : Type v} [Group G] (ρ : G →* Aut C) (π : C ⟶ X)
  (hπ : ∀ g, (ρ g).asIso.hom ≫ π = π)

include hπ in
private theorem action_mul (f : E ⟶ X) (g h : G) :
    restrictedAction ρ π hπ f (g * h) =
      restrictedAction ρ π hπ f h ≫ restrictedAction ρ π hπ f g := by
  apply pullback.hom_ext <;> simp [restrictedAction, Aut.mul_asIso]

include hπ in
private theorem action_one (f : E ⟶ X) : restrictedAction ρ π hπ f 1 = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [restrictedAction, Aut.one_asIso]

/-- Over the component of the mark, every geometric point lifts to the marked
component along a finite étale map. -/
private theorem lift_to_component {P : Scheme.{u}} [IsLocallyNoetherian P]
    (r : P ⟶ C) [IsFinite r] [Etale r] (a : P) (p : Spec (.of Ω) ⟶ C)
    (hp : Set.range p ⊆ connectedComponent (r a)) :
    ∃ b : Spec (.of Ω) ⟶ P, b ≫ r = p ∧ b (IsLocalRing.closedPoint Ω) ∈ connectedComponent a := by
  let V := connectedComponentOpen P a
  have : IsClosedImmersion V.ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]; exact isClosed_connectedComponent)
  have hc : IsClopen (Set.range (V.ι ≫ r)) :=
    ⟨(V.ι ≫ r).isClosedMap.isClosed_range, (V.ι ≫ r).isOpenMap.isOpen_range⟩
  have ha : r a ∈ Set.range (V.ι ≫ r) := ⟨⟨a, mem_connectedComponent⟩, rfl⟩
  obtain ⟨b, hb⟩ := Scheme.Hom.exists_lift_of_isSepClosed (V.ι ≫ r) p
    ⟨IsLocalRing.closedPoint Ω, hc.connectedComponent_subset ha (hp ⟨_, rfl⟩)⟩
  exact ⟨b ≫ V.ι, (Category.assoc ..).trans hb, (b (IsLocalRing.closedPoint Ω)).property⟩

include hπ in
/-- Every element of component inertia preserves each component above the mark
in a finite étale base change. -/
theorem inertia_preserves [IsLocallyNoetherian C] (f : E ⟶ X) [IsFinite f] [Etale f]
    (a : ↥(pullback π f)) {g : G} (hg : g ∈ componentInertia ρ (pullback.fst π f a)) :
    restrictedAction ρ π hπ f g a ∈ connectedComponent a := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨-, K, _, _, p, hfix, hp⟩ := hg
    obtain ⟨b, hb, hba⟩ := lift_to_component (pullback.fst π f) a p hp
    let i := restrictedAction ρ π hπ f g
    have hi : b ≫ i = b := by
      apply pullback.hom_ext
      · simp [i, restrictedAction]
        rw [← Category.assoc, hb, hfix]
      · simp [i, restrictedAction]
    have hfix' : i (b (IsLocalRing.closedPoint K)) = b (IsLocalRing.closedPoint K) := by
      rw [← Scheme.Hom.comp_apply, hi]
    have ha := i.continuous.image_connectedComponent_subset a
      ⟨b (IsLocalRing.closedPoint K), hba, hfix'⟩
    rw [connectedComponent_eq hba, ← connectedComponent_eq ha]
    exact mem_connectedComponent
  | one => rw [action_one]; simpa using (mem_connectedComponent : a ∈ connectedComponent a)
  | mul g h _ _ hg hh =>
    rw [action_mul, Scheme.Hom.comp_apply, connectedComponent_eq hg]
    exact (restrictedAction ρ π hπ f g).continuous.image_connectedComponent_subset a ⟨_, hh, rfl⟩
  | inv g _ hg =>
    have h := (restrictedAction ρ π hπ f g⁻¹).continuous.image_connectedComponent_subset a
      ⟨_, hg, rfl⟩
    rw [← Scheme.Hom.comp_apply, ← action_mul, inv_mul_cancel, action_one] at h
    change a ∈ connectedComponent _ at h
    rw [← connectedComponent_eq h]
    exact mem_connectedComponent

include hπ in
omit [IsAlgClosed Ω] in
/-- The two inclusions for an arbitrary pointed cover follow directly by
lifting fixed points and by projection. -/
theorem test_bounds [IsLocallyNoetherian C] (c : Spec (.of Ω) ⟶ C)
    (f : E ⟶ X) [IsFinite f] [Etale f] (e : Spec (.of Ω) ⟶ E) (he : e ≫ f = c ≫ π) :
    (componentInertia ρ (c (IsLocalRing.closedPoint Ω)) : Set G) ⊆ markedPullbackTest ρ π c f e ∧
    markedPullbackTest ρ π c f e ⊆ (componentStabilizer ρ (c (IsLocalRing.closedPoint Ω)) : Set G) := by
  constructor
  · intro g hg
    let a := pullback.lift c e he.symm
    have ha : pullback.fst π f (a (IsLocalRing.closedPoint Ω)) = c (IsLocalRing.closedPoint Ω) := by
      rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
    refine ⟨a, a ≫ restrictedAction ρ π hπ f g, pullback.lift_fst .., ?_, pullback.lift_snd ..,
      ?_, inertia_preserves ρ π hπ f _ (by rw [ha]; exact hg)⟩ <;> simp [a, restrictedAction]
  · rintro g ⟨a, b, ha, hb, -, -, h⟩
    have hm := (pullback.fst π f).continuous.image_connectedComponent_subset
      (a (IsLocalRing.closedPoint Ω)) ⟨_, h, rfl⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ha, hb] at hm
    exact hm

section Monodromy

variable [IsFinite π] [IsNormal C] [IsLocallyNoetherian X]
    (j : U ⟶ X) [IsOpenImmersion j] [Etale (pullback.snd π j)]
    [ConnectedSpace U] [IsLocallyNoetherian U]
    (s : Spec (.of Ω) ⟶ U) (p : Fiber s (cover (pullback.snd π j)))

/-- Over the open, two points with a common second coordinate lie in the
same component of the fibre product precisely when monodromy can move the
first coordinate while fixing the second. -/
theorem sameComponentOver_iff (q : Fiber s (cover (pullback.snd π j)))
    (Z : Cover X) (e : Fiber (s ≫ j) Z) :
    SameComponentOver π Z.obj.hom (p.left ≫ pullback.fst π j) (q.left ≫ pullback.fst π j) e.left ↔
      ∃ σ : FundamentalGroup s (geometricFiberFinite s), σ • p = q ∧
        fundamentalGroupMap j s (s ≫ j) rfl (geometricFiberFinite _) (geometricFiberFinite _) σ • e = e := by
  let f := Z.obj.hom
  let r := pullback.fst π f
  let t := pullback.fst π j
  let v := pullback.snd π j
  let i := pullback.fst r t
  let d := pullback.snd r t
  let w := i ≫ pullback.snd π f
  let Y := cover (d ≫ v)
  let m : Y ⟶ cover v := ObjectProperty.homMk (Over.homMk d)
  have hw : w ≫ f = (d ≫ v) ≫ j := by
    dsimp only [w, i, r, t, d, v]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, pullback.condition,
      Category.assoc, pullback.condition, Category.assoc]
  have he : e.left ≫ f = s ≫ j := Over.w e
  have lift (y : Fiber s (cover v)) : ∃ a : Fiber s Y, a ≫ m.hom = y ∧ a.left ≫ w = e.left := by
    have hy : y.left ≫ v = s := Over.w y
    have hy' : (y.left ≫ t) ≫ π = e.left ≫ f := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hy, he]
    let b := pullback.lift (y.left ≫ t) e.left hy'
    let l := pullback.lift b y.left (show b ≫ r = _ from pullback.lift_fst ..)
    have hl : l ≫ d = y.left := pullback.lift_snd ..
    refine ⟨Over.homMk l ?_, Over.OverMorphism.ext hl, ?_⟩
    · change l ≫ d ≫ v = s
      rw [← Category.assoc, hl, hy]
    · change l ≫ i ≫ pullback.snd π f = e.left
      rw [← Category.assoc, pullback.lift_fst, pullback.lift_snd]
  obtain ⟨a, ha, haw⟩ := lift p
  obtain ⟨b, hb, hbw⟩ := lift q
  have had : a.left ≫ d = p.left := congrArg (fun z => z.left) ha
  have hbd : b.left ≫ d = q.left := congrArg (fun z => z.left) hb
  have har : (a.left ≫ i) ≫ r = p.left ≫ t := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, had]
  have hbr : (b.left ≫ i) ≫ r = q.left ≫ t := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hbd]
  have hae : (a.left ≫ i) ≫ pullback.snd π f = e.left := (Category.assoc ..).trans haw
  have hbe : (b.left ≫ i) ≫ pullback.snd π f = e.left := (Category.assoc ..).trans hbw
  let α := fundamentalGroupMap j s (s ≫ j) rfl (geometricFiberFinite _) (geometricFiberFinite _)
  have heval (σ : FundamentalGroup s (geometricFiberFinite s)) :
      (α σ • e).left = (σ • a).left ≫ w :=
    fundamentalGroupMap_smul_left_of_comp j s (s ≫ j) rfl _ _ σ e a w hw haw
  constructor
  · rintro ⟨a', b', ha', hb', hae', hbe', h⟩
    have ea : a' = a.left ≫ i := pullback.hom_ext (ha'.trans har.symm) (hae'.trans hae.symm)
    have eb : b' = b.left ≫ i := pullback.hom_ext (hb'.trans hbr.symm) (hbe'.trans hbe.symm)
    rw [ea, eb, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
    have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian π
    have hr := EtaleNormalLocallyIrreducible.stalk_isDomain_isIntegrallyClosed_of_etale r
      (fun c => ⟨IsNormal.stalk_isDomain c, IsNormal.stalk_normal c⟩)
    obtain ⟨σ, hσ⟩ := (orbit_iff s Y a b).mpr (mem_component_of_open i
      (fun z => (hr z).1) _ _ h)
    refine ⟨σ, ?_, Over.OverMorphism.ext ((heval σ).trans ?_)⟩
    · rw [← ha, smul_naturality, hσ, hb]
    · rw [hσ, hbw]
  · rintro ⟨σ, hσ, hfix⟩
    have hσd : (σ • a).left ≫ d = q.left := by
      have hh : (σ • a) ≫ m.hom = q := by rw [← smul_naturality, ha, hσ]
      exact congrArg (fun z => z.left) hh
    have hσw : (σ • a).left ≫ w = e.left := (heval σ).symm.trans (congrArg (fun z => z.left) hfix)
    have hσb : σ • a = b := by
      apply Over.OverMorphism.ext
      apply pullback.hom_ext _ (hσd.trans hbd.symm)
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.condition, ← Category.assoc, hσd, hbr]
      · rw [Category.assoc, hbe]; exact hσw
    have h := (orbit_iff s Y a b).mp ⟨σ, hσb⟩
    exact ⟨a.left ≫ i, b.left ≫ i, har, hbr, hae, hbe,
      i.continuous.image_connectedComponent_subset _ ⟨_, h, rfl⟩⟩

/-- The test is the monodromy image of the inverse image of the point stabilizer. -/
theorem test_eq (Z : Cover X) (e : Fiber (s ≫ j) Z) :
    let α := fundamentalGroupMap j s (s ≫ j) rfl (geometricFiberFinite s)
      (geometricFiberFinite (s ≫ j))
    markedPullbackTest ρ π (p.left ≫ pullback.fst π j) Z.obj.hom e.left =
      monodromyImage ρ π hπ j s p ((MulAction.stabilizer _ e).comap α) := by
  intro α
  ext g
  have hp : p.left ≫ pullback.snd π j = s := Over.w p
  let q : Fiber s (cover (pullback.snd π j)) :=
    Over.homMk (p.left ≫ restrictedAction ρ π hπ j g) (by
      change (p.left ≫ restrictedAction ρ π hπ j g) ≫ pullback.snd π j = s
      simp [restrictedAction, hp])
  have hq : q.left ≫ pullback.fst π j =
      (p.left ≫ pullback.fst π j) ≫ (ρ g).asIso.hom := by
    change (p.left ≫ restrictedAction ρ π hπ j g) ≫ pullback.fst π j = _
    simp [restrictedAction]
  change SameComponentOver π _ _ _ _ ↔ _
  rw [← hq, sameComponentOver_iff π j s p q Z e]
  constructor
  · rintro ⟨σ, hσ, he⟩
    exact ⟨σ, he, congrArg (fun z => z.left) hσ⟩
  · rintro ⟨σ, he, hσ⟩
    exact ⟨σ, Over.OverMorphism.ext hσ, he⟩

variable [ConnectedSpace X]

/-- For one pointed cover the component test realizes the entire kernel image. -/
theorem exists_test_eq_kernel :
    let α := fundamentalGroupMap j s (s ≫ j) rfl (geometricFiberFinite s)
      (geometricFiberFinite (s ≫ j))
    ∃ (Z : Cover X) (e : Fiber (s ≫ j) Z),
      markedPullbackTest ρ π (p.left ≫ pullback.fst π j) Z.obj.hom e.left =
        monodromyImage ρ π hπ j s p α.ker := by
  intro α
  obtain ⟨Z, e, he⟩ := exists_cover_for_kernel_orbit j s _ p
  refine ⟨Z, e, ?_⟩
  rw [test_eq ρ π hπ j s p Z e]
  ext g
  constructor
  · rintro ⟨σ, hσ, h⟩
    obtain ⟨τ, hτ, ht⟩ := he σ hσ
    exact ⟨τ, hτ, by rw [ht, h]⟩
  · rintro ⟨τ, hτ, h⟩
    refine ⟨τ, ?_, h⟩
    change α τ • e = e
    rw [show α τ = 1 from hτ, one_smul]

/-- Geometric inertia lies in the monodromy image of the kernel, without a
torsor assumption. -/
theorem inertia_subset_kernel (x : C) (hx : x ∈ Set.range (p.left ≫ pullback.fst π j)) :
    (componentInertia ρ x : Set G) ⊆ monodromyImage ρ π hπ j s p
      (fundamentalGroupMap j s (s ≫ j) rfl (geometricFiberFinite s)
        (geometricFiberFinite (s ≫ j))).ker := by
  obtain ⟨Z, e, he⟩ := exists_test_eq_kernel ρ π hπ j s p
  rw [← he]
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨z, rfl⟩ := hx
  have hz : z = IsLocalRing.closedPoint Ω := Subsingleton.elim (α := ↥(Spec (.of Ω))) _ _
  rw [hz]
  refine (test_bounds ρ π hπ _ _ _ ?_).1
  have hp : p.left ≫ pullback.snd π j = s := Over.w p
  rw [Category.assoc, pullback.condition, ← Category.assoc, hp]
  exact Over.w e

end Monodromy
end EtaleInertiaTest
end Langlands.AlgebraicGeometry

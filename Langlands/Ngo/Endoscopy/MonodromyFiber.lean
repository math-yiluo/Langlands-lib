import Langlands.Ngo.Endoscopy.Monodromy
import Langlands.AlgebraicGeometry.FiniteEtale.ConnectedCoverFiber
import Langlands.AlgebraicGeometry.LocallyNoetherianConnectedComponentOpenProof
import Langlands.AlgebraicGeometry.EtaleNormalLocallyIrreducible

/-! # Frame differences and geometric transport on finite étale covers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.FiniteEtale

universe u v w

namespace Langlands.Ngo.EtaleRightTorsor.Monodromy

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {D : Type v} [Group D] {T S R : Over X}

/-- The locally constant coordinate of one frame relative to another. -/
def coord (P : EtaleRightTorsor X D) (a b : P.F.obj (op T)) : LocallyConstant T.left D :=
  (P.simply_transitive a b).choose

variable (P : EtaleRightTorsor X D)

theorem act_coord (a b : P.F.obj (op T)) : P.act a (coord P a b) = b :=
  (P.simply_transitive a b).choose_spec.1

theorem coord_eq (a b : P.F.obj (op T)) {d : LocallyConstant T.left D} (h : P.act a d = b) :
    coord P a b = d := (P.simply_transitive a b).unique (act_coord P a b) h

theorem coord_mul (a b c : P.F.obj (op T)) :
    coord P a b * coord P b c = coord P a c := by
  symm
  apply coord_eq
  rw [← P.act_mul, act_coord, act_coord]

theorem coord_map (f : S ⟶ T) (a b : P.F.obj (op T)) :
    coord P (P.F.map f.op a) (P.F.map f.op b) = (coord P a b).comap f.left.base.hom := by
  apply coord_eq
  rw [← P.restrict_act, act_coord]

theorem res_comp (f : R ⟶ S) (g : S ⟶ T) (a : P.F.obj (op T)) :
    P.F.map f.op (P.F.map g.op a) = P.F.map (f ≫ g).op a := by
  rw [op_comp, Functor.map_comp, types_comp_apply]

/-- Concrete products in the slice. -/
abbrev pairObj (T S : Over X) := Over.mk (pullback.fst T.hom S.hom ≫ T.hom)

abbrev fst (T S : Over X) : pairObj T S ⟶ T := Over.homMk (pullback.fst _ _) rfl

abbrev snd (T S : Over X) : pairObj T S ⟶ S := Over.homMk (pullback.snd _ _) pullback.condition.symm

abbrev pair (f : R ⟶ T) (g : R ⟶ S) : R ⟶ pairObj T S :=
  Over.homMk (pullback.lift f.left g.left ((Over.w f).trans (Over.w g).symm)) (by
    dsimp only [pairObj, Over.mk_hom]
    rw [← Category.assoc, pullback.lift_fst, Over.w])

@[simp, reassoc] theorem pair_fst (f : R ⟶ T) (g : R ⟶ S) : pair f g ≫ fst T S = f :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ _)

@[simp, reassoc] theorem pair_snd (f : R ⟶ T) (g : R ⟶ S) : pair f g ≫ snd T S = g :=
  Over.OverMorphism.ext (pullback.lift_snd _ _ _)

theorem pair_ext {a b : R ⟶ pairObj T S} (hf : a ≫ fst T S = b ≫ fst T S)
    (hs : a ≫ snd T S = b ≫ snd T S) : a = b := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact congrArg (fun e => e.left) hf
  · exact congrArg (fun e => e.left) hs

abbrev both (Y Z : Cover X) : Cover X :=
  ⟨pairObj Y.obj Z.obj, by dsimp [pairObj]; infer_instance, by dsimp [pairObj]; infer_instance⟩

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {x : Spec (.of Ω) ⟶ X} {Y Z : Cover X}

abbrev pt (y : Fiber x Y) := y.left (IsLocalRing.closedPoint Ω)

theorem move (γ : endoscopicPiOne x) (a : Y.obj ⟶ Z.obj) (y : Fiber x Y) :
    transport γ Z (y ≫ a) = transport γ Y y ≫ a :=
  smul_naturality x (geometricFiberFinite x) (ObjectProperty.homMk a) γ y

omit [IsAlgClosed Ω] in
theorem surj [ConnectedSpace X] (y : Fiber x Y) : Function.Surjective Y.obj.hom := by
  have : Nonempty Y.obj.left := ⟨pt y⟩
  exact EtaleNormalLocallyIrreducible.surjective_of_isFinite_of_etale Y.obj.hom

variable [IsLocallyNoetherian X]

/-- A connected component gives a finite étale subcover. -/
theorem component (Y : Cover X) (z : Y.obj.left) :
    ∃ (C : Cover X) (_ : ConnectedSpace C.obj.left) (i : C.obj ⟶ Y.obj),
      IsOpenImmersion i.left ∧ Set.range i.left = connectedComponent z := by
  have : IsLocallyNoetherian Y.obj.left := LocallyOfFiniteType.isLocallyNoetherian Y.obj.hom
  let U : Y.obj.left.Opens := ⟨connectedComponent z,
    locallyNoetherianConnectedComponentOpen_proof _ _⟩
  have hr : Set.range U.ι = connectedComponent z := U.range_ι
  have : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion _
    (hr.symm ▸ isClosed_connectedComponent)
  exact ⟨cover (U.ι ≫ Y.obj.hom), isConnected_iff_connectedSpace.mp isConnected_connectedComponent,
    Over.homMk U.ι rfl, inferInstanceAs (IsOpenImmersion U.ι), hr⟩

omit [IsLocallyNoetherian X] [IsAlgClosed Ω] in
theorem factor {C : Cover X} (i : C.obj ⟶ Y.obj) [IsOpenImmersion i.left]
    (y : Fiber x Y) (h : pt y ∈ Set.range i.left) : ∃ c : Fiber x C, c ≫ i = y := by
  have hs : Set.range y.left ⊆ Set.range i.left := by
    rintro _ ⟨z, rfl⟩
    rw [show z = IsLocalRing.closedPoint Ω from Subsingleton.elim (α := PrimeSpectrum Ω) _ _]
    exact h
  let a := IsOpenImmersion.lift i.left y.left hs
  have ha : a ≫ i.left = y.left := IsOpenImmersion.lift_fac ..
  exact ⟨Over.homMk a (by rw [← Over.w i, ← Category.assoc, ha, Over.w]), Over.OverMorphism.ext ha⟩

omit [IsAlgClosed Ω] in
theorem connectedRefinement (y : Fiber x Y) :
    ∃ (C : Cover X) (_ : ConnectedSpace C.obj.left) (i : C.obj ⟶ Y.obj) (c : Fiber x C),
      c ≫ i = y := by
  obtain ⟨C, hC, i, hi, hr⟩ := component Y (pt y)
  exact ⟨C, hC, i, factor i y (hr.symm ▸ mem_connectedComponent)⟩

theorem lc_move {A : Type w} (d : LocallyConstant Y.obj.left A) (y : Fiber x Y)
    (γ : endoscopicPiOne x) : d (pt (transport γ Y y)) = d (pt y) := by
  obtain ⟨C, hC, i, c, rfl⟩ := connectedRefinement y
  rw [move]
  exact (d.comap i.left.base.hom).apply_eq_of_preconnectedSpace (pt (transport γ C c)) (pt c)

omit [IsLocallyNoetherian X] [IsAlgClosed Ω] in
theorem coord_at (a b : P.F.obj (op Y.obj)) (y : Fiber x Y) :
    coord P (P.F.map y.op a) (P.F.map y.op b) = LocallyConstant.const _ (coord P a b (pt y)) := by
  rw [coord_map]
  ext z
  rw [show z = IsLocalRing.closedPoint Ω from Subsingleton.elim (α := PrimeSpectrum Ω) _ _]
  rfl

/-- Two sections equal at the reference lift remain equal along every loop. -/
theorem transport_eq (a b : P.F.obj (op Y.obj)) (y : Fiber x Y)
    (h : P.F.map y.op a = P.F.map y.op b) (γ : endoscopicPiOne x) :
    P.F.map (transport γ Y y).op a = P.F.map (transport γ Y y).op b := by
  have hc := coord_at P a b y
  rw [h, coord_eq P _ _ (P.act_one _)] at hc
  have he := act_coord P (P.F.map (transport γ Y y).op a) (P.F.map (transport γ Y y).op b)
  rw [coord_at, lc_move, ← hc, P.act_one] at he
  exact he

variable [ConnectedSpace X]

omit [IsLocallyNoetherian X] in
theorem liftPoint (x : Spec (.of Ω) ⟶ X) (Y : Cover X) [Nonempty Y.obj.left] :
    Nonempty (Fiber x Y) := by
  obtain ⟨a, ha⟩ := Scheme.Hom.exists_lift_of_isSepClosed Y.obj.hom x
    ⟨IsLocalRing.closedPoint Ω, EtaleNormalLocallyIrreducible.surjective_of_isFinite_of_etale
      Y.obj.hom _⟩
  exact ⟨Over.homMk a ha⟩

theorem meets (x : Spec (.of Ω) ⟶ X) (Y : Cover X) (z : Y.obj.left) :
    ∃ y : Fiber x Y, pt y ∈ connectedComponent z := by
  obtain ⟨C, hC, i, _, hr⟩ := component Y z
  obtain ⟨c⟩ := liftPoint x C
  exact ⟨c ≫ i, hr ▸ (show pt (c ≫ i) ∈ Set.range i.left from ⟨pt c, rfl⟩)⟩

theorem lc_ext {A : Type w} (x : Spec (.of Ω) ⟶ X) (Y : Cover X)
    {d e : LocallyConstant Y.obj.left A} (h : ∀ y : Fiber x Y, d (pt y) = e (pt y)) : d = e := by
  ext z
  obtain ⟨y, hy⟩ := meets x Y z
  exact (d.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent hy).trans
    ((h y).trans (e.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent))

theorem same_component (y y' : Fiber x Y) (h : pt y' ∈ connectedComponent (pt y)) :
    ∃ γ : endoscopicPiOne x, transport γ Y y = y' := by
  obtain ⟨C, hC, i, hi, hr⟩ := component Y (pt y)
  obtain ⟨a, ha⟩ := factor i y (hr.symm ▸ mem_connectedComponent)
  obtain ⟨b, hb⟩ := factor i y' (hr.symm ▸ h)
  obtain ⟨γ, hγ⟩ := exists_smul_eq_of_connectedSpace x (geometricFiberFinite x) C a b
  exact ⟨γ, by rw [← ha, move, show transport γ C a = b from hγ, hb]⟩

/-- Invariant labels on the geometric fibre extend to the scheme. -/
theorem extend {A : Type w} (b : Fiber x Y → A)
    (h : ∀ γ : endoscopicPiOne x, ∀ y, b (transport γ Y y) = b y) :
    ∃ d : LocallyConstant Y.obj.left A, ∀ y : Fiber x Y, d (pt y) = b y := by
  choose r hr using meets x Y
  have he (z : Y.obj.left) (y : Fiber x Y) (hy : pt y ∈ connectedComponent z) :
      b (r z) = b y := by
    obtain ⟨γ, hγ⟩ := same_component y (r z) (by rw [← connectedComponent_eq hy]; exact hr z)
    rw [← hγ, h]
  refine ⟨⟨fun z => b (r z), ?_⟩, fun y => he _ _ mem_connectedComponent⟩
  have : IsLocallyNoetherian Y.obj.left := LocallyOfFiniteType.isLocallyNoetherian Y.obj.hom
  apply (IsLocallyConstant.iff_exists_open _).2
  intro z
  refine ⟨connectedComponent z, locallyNoetherianConnectedComponentOpen_proof _ z,
    mem_connectedComponent, fun t ht => ?_⟩
  exact he t (r z) (by rw [← connectedComponent_eq ht]; exact hr z)

omit [ConnectedSpace X] [IsLocallyNoetherian X] [IsAlgClosed Ω] in
theorem free (a : P.Frame x) {d e : D}
    (h : P.act a (LocallyConstant.const _ d) = P.act a (LocallyConstant.const _ e)) : d = e := by
  have he := (P.simply_transitive a _).unique h rfl
  exact DFunLike.congr_fun he (IsLocalRing.closedPoint Ω)

omit [ConnectedSpace X] in
theorem section_monodromy (y : Fiber x Y) (a : P.F.obj (op Y.obj)) :
    ∃ ρ, P.HasMonodromy x (P.F.map y.op a) ρ := by
  let p := P.F.map y.op a
  let d (z : Fiber x Y) := coord P p (P.F.map z.op a) (IsLocalRing.closedPoint Ω)
  have hd (z : Fiber x Y) : P.F.map z.op a = P.act p (LocallyConstant.const _ (d z)) := by
    have e : LocallyConstant.const (Over.mk x).left (d z) = coord P p (P.F.map z.op a) := by
      ext t
      rw [show t = IsLocalRing.closedPoint Ω from Subsingleton.elim (α := PrimeSpectrum Ω) _ _]
      rfl
    rw [e, act_coord]
  let r (γ : endoscopicPiOne x) := d (γ • y)
  have hr (γ : endoscopicPiOne x) : P.F.map (γ • y).op a = P.act p (LocallyConstant.const _ (r γ)) := hd _
  have hmul (γ δ : endoscopicPiOne x) : r (γ * δ) = r γ * r δ := by
    apply free P p
    rw [← hr, mul_smul]
    let s := P.act a (LocallyConstant.const _ (r δ))
    let u := fst Y.obj Y.obj
    let v := snd Y.obj Y.obj
    have h : P.F.map (pair (δ • y) y).op (P.F.map u.op a) =
        P.F.map (pair (δ • y) y).op (P.F.map v.op s) := by
      rw [res_comp, res_comp, pair_fst, pair_snd, P.restrict_act]
      exact hr δ
    have e := transport_eq P (Y := both Y Y) _ _ _ h γ
    rw [res_comp, res_comp, ← move, ← move, pair_fst, pair_snd, P.restrict_act] at e
    refine e.trans ?_
    change P.act (P.F.map (γ • y).op a) _ = _
    rw [hr, P.act_mul]
    rfl
  have hone : r 1 = 1 := by
    apply free P p
    rw [← hr, one_smul]
    exact (P.act_one p).symm
  refine ⟨⟨⟨r, hone⟩, hmul⟩, ?_, Y, y, a, rfl, hr⟩
  exact (IsLocallyConstant.of_discrete d).comp_continuous
    (continuous_evaluation x (geometricFiberFinite x) Y y)

omit [ConnectedSpace X] in
theorem unique (p : P.Frame x) (ρ σ : endoscopicPiOne x →* D)
    (h : P.HasMonodromy x p ρ) (k : P.HasMonodromy x p σ) : ρ = σ := by
  obtain ⟨_, Y, y, a, ha, hr⟩ := h
  obtain ⟨_, Z, z, b, hb, hs⟩ := k
  ext γ
  apply free P p
  rw [← hr, ← hs]
  have e := transport_eq P (Y := both Y Z) (P.F.map (fst Y.obj Z.obj).op a)
    (P.F.map (snd Y.obj Z.obj).op b) (pair y z) (by
      rw [res_comp, res_comp, pair_fst, pair_snd, ha, hb]) γ
  rw [res_comp, res_comp, ← move, ← move, pair_fst, pair_snd] at e
  exact e

end Langlands.Ngo.EtaleRightTorsor.Monodromy

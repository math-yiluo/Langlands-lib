import Langlands.Representation.Aubert.Twisted.ExchangedSupports
import Langlands.Representation.Aubert.General.TerminalLinear
import Langlands.Representation.Category.RestrictionSubquotients

/-! # Functoriality and exchanged supports for the signed terminal quotient -/

noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Aubert.Twisted.IndexTwo
open CategoryTheory Langlands.Aubert.General

universe i g r
variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {ι : Type i} [Fintype ι] [LinearOrder ι]

/-- A standard family in removed-root order with the action of the outside involution. -/
structure TerminalData (D : IndexTwo H) (ι : Type i) [LinearOrder ι] where
  isOpen : IsOpen (H : Set G)
  P : Finset ι → Subgroup H
  M : Finset ι → Subgroup H
  U : Finset ι → Subgroup H
  dec : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s)
  closed : ∀ s, IsClosed (U s : Set H)
  unimod : ∀ s, IsUnimodularModulus (U s) (closed s)
  anti : Antitone P
  mono : Monotone U
  action : FamilyTwist P M U
  conj : ∀ g, action.θ g = D.conjugation g
  square : Function.Involutive action.a

namespace TerminalData
variable {D : IndexTwo H} (C : TerminalData D ι) (k : ℕ)

local notation "res" => SmoothRep.restrictSubgroup H
local notation "restr" => SmoothRep.restrictSubgroupFunctor H

/-- The ordinary terminal functor at the indicated degree. -/
abbrev connected : SmoothRep.{0,g,max g r} ℂ H ⥤ SmoothRep.{0,g,max i g r} ℂ H :=
  Complex.terminalFunctor.{i,g,r} C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono k

omit [Fintype ι] in
theorem component (A : SmoothRep.{0,g,max g r} ℂ G) (h : H) (v : res A) :
    A.representation D.ε ((res A).representation h v) =
      (res A).representation (C.action.θ h) (A.representation D.ε v) := by
  rw [C.conj]
  exact D.restrict_epsilon A.representation h v

/-- The signed extension on the same quotient space as the ordinary terminal functor. -/
abbrev fullObj (A : SmoothRep.{0,g,max g r} ℂ G) : SmoothRep.{0,g,max i g r} ℂ G :=
  terminalExtensionObject D C.dec C.closed C.unimod C.anti C.mono C.action C.conj C.square
    (res A) (A.representation D.ε) (C.component A) (D.epsilon_epsilon A.representation) C.isOpen k

/-- Apply the ordinary terminal map and keep the full action. -/
abbrev fullMap {A B : SmoothRep.{0,g,max g r} ℂ G} (f : A ⟶ B) : C.fullObj k A ⟶ C.fullObj k B :=
  SmoothRep.ofHom (terminalMapExtension D C.dec C.closed C.unimod C.anti C.mono C.action C.conj
    C.square (res A) (A.representation D.ε) (C.component A) (D.epsilon_epsilon A.representation)
    (A' := res B) (B.representation D.ε) (C.component B) (D.epsilon_epsilon B.representation)
    ((restr).map f) (fun v => Representation.IntertwiningMap.isIntertwining _ _
      (SmoothRep.hom f) D.ε v) k)

omit [LocallyCompactSpace H] [NonarchimedeanGroup H] in
private theorem evaluate {A B : SmoothRep.{0,g,r} ℂ H} {u v : A ⟶ B} (h : u = v) (x : A) :
    SmoothRep.hom u x = SmoothRep.hom v x := by rw [h]

private theorem ext {A B : SmoothRep.{0,g,r} ℂ G} {u v : A ⟶ B}
    (h : ∀ x : A, SmoothRep.hom u x = SmoothRep.hom v x) : u = v := by
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  exact DFunLike.ext _ _ h

/-- The full smooth functor at degree `k`. This is the Aubert duality model on the
support category with that terminal degree. -/
def fullFunctor : SmoothRep.{0,g,max g r} ℂ G ⥤ SmoothRep.{0,g,max i g r} ℂ G where
  obj := C.fullObj k
  map f := C.fullMap k f
  map_id A := by
    apply ext
    intro x
    have e := evaluate ((C.connected k).map_id (res A))
    exact e x
  map_comp f g := by
    apply ext
    intro x
    have e := evaluate ((C.connected k).map_comp ((restr).map f) ((restr).map g))
    exact e x

instance fullFunctor_additive : (C.fullFunctor.{i,g,r} k).Additive where
  map_add {A B} f g := by
    apply ext
    intro x
    have e := evaluate ((C.connected k).map_add (f := (restr).map f) (g := (restr).map g))
    exact e x

instance fullFunctor_linear : (C.fullFunctor.{i,g,r} k).Linear ℂ where
  map_smul f c := by
    apply ext
    intro x
    have e := evaluate ((C.connected k).map_smul c ((restr).map f))
    exact e x

theorem full_mem (A : SmoothRep.{0,g,max g r} ℂ G) (h : H) (x : (C.fullFunctor k).obj A) :
    ((C.fullFunctor k).obj A).representation h x = ((C.connected k).obj (res A)).representation h x :=
  terminalExtension_apply_of_mem D C.dec C.closed C.unimod C.anti C.mono C.action C.conj C.square
    (res A) _ (C.component A) (D.epsilon_epsilon A.representation) k h x

/-- The restriction identification is the identity on vectors. -/
def restriction : C.fullFunctor.{i,g,r} k ⋙ restr ≅ restr ⋙ C.connected k :=
  NatIso.ofComponents (fun A => {
    hom := SmoothRep.ofHom ⟨LinearMap.id, fun h => LinearMap.ext (C.full_mem k A h)⟩
    inv := SmoothRep.ofHom ⟨LinearMap.id, fun h => LinearMap.ext fun x => (C.full_mem k A h x).symm⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }) (fun _ => rfl)

/-- The signed action of the outside element in the connected model. -/
abbrev outside (A : SmoothRep.{0,g,max g r} ℂ G) :
    Module.End ℂ ((C.connected k).obj (res A)) :=
  terminalTwist C.dec C.closed C.unimod C.anti C.mono C.action (res A) (res A)
    (A.representation D.ε) (C.component A) k

/-- Compatibility on a conjugate pair of maps, on the underlying vector spaces. -/
def ConjugateMaps {X Y : SmoothRep.{0,g,r} ℂ H}
    (E : Module.End ℂ X) (E' : Module.End ℂ Y) (f f' : X ⟶ Y) : Prop :=
  ∀ x : X, SmoothRep.hom f' (E x) = E' (SmoothRep.hom f x)

/-- Naturality for two maps of restrictions conjugate by the outside elements. -/
theorem map_component {A B : SmoothRep.{0,g,max g r} ℂ G} (f f' : res A ⟶ res B)
    (hf : ∀ x : A, SmoothRep.hom f' (A.representation D.ε x) =
      B.representation D.ε (SmoothRep.hom f x)) :
    ConjugateMaps (X := (C.connected.{i,g,r} k).obj (res A))
      (Y := (C.connected.{i,g,r} k).obj (res B)) (C.outside.{i,g,r} k A) (C.outside.{i,g,r} k B)
      ((C.connected.{i,g,r} k).map f) ((C.connected.{i,g,r} k).map f') :=
  terminalMap_terminalTwist C.dec C.closed C.unimod C.anti C.mono C.action
    (res A) (res A) (A.representation D.ε) (C.component A) (A' := res B) (B' := res B)
    (B.representation D.ε) (C.component B) f f' hf k

variable {A : SmoothRep.{0,g,max g r} ℂ G}

/-- The projection as a morphism on the restriction. -/
def projection (p : D.Support A.representation) : res A ⟶ res A :=
  SmoothRep.ofHom ⟨p.p, fun h => LinearMap.ext (p.comm h)⟩

private def lifted {V : Type r} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ H V}
    {E : Module.End ℂ V} {hE : ∀ (h : H) x, E (σ h x) = σ (D.conjugation h) (E x)}
    {he : ∀ x, E (E x) = x} (p : σ.IntertwiningMap σ) (hp : ∀ x, p (p x) = p x)
    (hc : ∀ x, E x - p (E x) = E (p x)) : D.Support (D.extend σ E hE he) where
  p := p.toLinearMap
  comm h x := by
    rw [D.extend_apply_of_mem, D.extend_apply_of_mem]
    exact Representation.IntertwiningMap.isIntertwining σ σ p h x
  idem := hp
  total x := by
    rw [D.extend_epsilon, D.extend_epsilon]
    have a := hc (E x)
    rw [he] at a
    change p x + E (p (E x)) = x
    rw [← a, add_comm, sub_add_cancel]

private def transfer {X : SmoothRep.{0,g,r} ℂ H}
    (F : SmoothRep.{0,g,r} ℂ H ⥤ SmoothRep.{0,g,i} ℂ H) [F.Additive]
    (E : Module.End ℂ (F.obj X))
    {hE : ∀ (h : H) x, E ((F.obj X).representation h x) =
      (F.obj X).representation (D.conjugation h) (E x)} {he : ∀ x, E (E x) = x}
    (p : X ⟶ X) (hp : p ≫ p = p)
    (hc : ConjugateMaps (X := F.obj X) (Y := F.obj X) E E (F.map p) (F.map (𝟙 X - p))) :
    D.Support (D.extend (F.obj X).representation E hE he) := by
  refine lifted (D := D) (E := E) (σ := (F.obj X).representation) (hE := hE) (he := he)
    (SmoothRep.hom (F.map p)) ?_ ?_
  · have e := F.map_comp p p
    rw [hp] at e
    exact evaluate e.symm
  · rw [Functor.map_sub, F.map_id] at hc
    exact hc

/-- The full signed action exchanges the images of the two support projections,
including when the permutation of the roots reverses orientation. -/
def mapSupport (p : D.Support A.representation) :
    D.Support ((C.fullFunctor.{i,g,r} k).obj A).representation := by
  let q := projection (A := A) p
  have hq : q ≫ q = q := by
    apply ext
    exact p.idem
  have h : ∀ y : A, SmoothRep.hom (𝟙 (res A) - q) (A.representation D.ε y) =
      A.representation D.ε (SmoothRep.hom q y) := by
    intro y
    change A.representation D.ε y - p.p (A.representation D.ε y) = A.representation D.ε (p.p y)
    have hy := p.total (A.representation D.ε y)
    rw [D.epsilon_epsilon] at hy
    exact sub_eq_of_eq_add' hy.symm
  have hc := C.map_component k (A := A) (B := A) q (𝟙 _ - q) h
  refine transfer (D := D) (X := res A) (C.connected.{i,g,r} k) (C.outside.{i,g,r} k A)
    (hE := ?_) (he := ?_) q hq hc
  · intro g x
    have hθ := terminalTwist_representation C.dec C.closed C.unimod C.anti C.mono C.action
      (res A) (res A) (A.representation D.ε) (C.component A) k g x
    rw [C.conj] at hθ
    exact hθ
  · exact terminalTwist_terminalTwist C.dec C.closed C.unimod C.anti C.mono C.action
      (res A) (res A) (A.representation D.ε) (C.component A) (A.representation D.ε)
      (C.component A) (theta_theta D C.action C.conj) C.square (D.epsilon_epsilon A.representation) k

end TerminalData
end Langlands.Aubert.Twisted.IndexTwo

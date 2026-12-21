import Langlands.Endoscopy.Rigid.Global.FiniteFactorization
import Langlands.Endoscopy.Rigid.Cohomology

/-! # Global rigid cohomology

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations*, §3.6. We use geometric point groups with the Galois action
and continuous cocycles for the discrete topology on coefficients.
The construction is uniform in the extension representing the chosen class.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois TwistedConjugacy StableOrbit

universe u w w'

variable {F : Type u} [Field F] [NumberField F]
  (ι : PlaceEmbeddings F (AlgebraicClosure F))

/-- A profinite extension of the absolute Galois group by the global rigid band,
with the prescribed conjugation action. The extension class is a separate datum. -/
structure PExtension where
  carrier : Type u
  [group : Group carrier]
  [topologicalSpace : TopologicalSpace carrier]
  [isTopologicalGroup : IsTopologicalGroup carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  [totallyDisconnectedSpace : TotallyDisconnectedSpace carrier]
  incl : P ι (AlgebraicClosure F) →ₜ* carrier
  injective_incl : Function.Injective incl
  proj : carrier →ₜ* Gal(AlgebraicClosure F/F)
  surjective_proj : Function.Surjective proj
  range_incl : incl.toMonoidHom.range = proj.toMonoidHom.ker
  conj_incl : ∀ (e : carrier) (x : P ι (AlgebraicClosure F)),
    e * incl x * e⁻¹ = incl (proj e • x)

attribute [instance] PExtension.group PExtension.topologicalSpace PExtension.isTopologicalGroup
  PExtension.compactSpace PExtension.t2Space PExtension.totallyDisconnectedSpace

variable {ι} (E : PExtension ι)

theorem PExtension.proj_incl (x : P ι (AlgebraicClosure F)) : E.proj (E.incl x) = 1 := by
  have h : E.incl x ∈ E.incl.toMonoidHom.range := ⟨x, rfl⟩
  rw [E.range_incl] at h
  exact h

instance PExtension.pointAction (G : Type w) [Group G]
    [MulDistribMulAction Gal(AlgebraicClosure F/F) G] : MulDistribMulAction E.carrier G :=
  MulDistribMulAction.compHom G E.proj.toMonoidHom

theorem PExtension.smul_def {G : Type w} [Group G] [MulDistribMulAction Gal(AlgebraicClosure F/F) G]
    (e : E.carrier) (g : G) : e • g = E.proj e • g := rfl

variable (G : Type w) [Group G] [MulDistribMulAction Gal(AlgebraicClosure F/F) G] (Z : Subgroup G)

/-- Global rigid cocycles are locally constant left cocycles with band values in `Z`. -/
def IsRigidCocycle (z : Cocycle E.carrier G) : Prop :=
  IsLocallyConstant z.val ∧ ∀ x, z.val (E.incl x) ∈ Z

/-- The set `Z¹(P → E, Z → G)` on geometric points. -/
abbrev RigidCocycle := {z : Cocycle E.carrier G // IsRigidCocycle E G Z z}

/-- Restrict the ordinary cohomology relation to the rigid cocycles. -/
def rigidSetoid : Setoid (RigidCocycle E G Z) :=
  Setoid.comap Subtype.val (cohomologySetoid E.carrier G)

/-- The cohomology set `H¹(P → E, Z → G)` of §3.6. -/
abbrev RigidH1 := Quotient (rigidSetoid E G Z)

variable {G Z}

/-- The class of a global rigid cocycle. -/
def RigidH1.mk (z : RigidCocycle E G Z) : RigidH1 E G Z := Quotient.mk _ z

instance : One (RigidCocycle E G Z) :=
  ⟨⟨⟨fun _ => 1, fun _ _ => by rw [smul_one, mul_one]⟩,
    IsLocallyConstant.const 1, fun _ => Z.one_mem⟩⟩

instance : One (RigidH1 E G Z) := ⟨RigidH1.mk E 1⟩

/-- The homomorphism on the band induced by a cocycle. -/
def restrictCocycle (z : RigidCocycle E G Z) : P ι (AlgebraicClosure F) →* G where
  toFun x := z.val.val (E.incl x)
  map_one' := by rw [map_one]; exact cocycle_one z.val
  map_mul' x y := by
    rw [map_mul, z.val.property, E.smul_def, E.proj_incl, one_smul]

theorem restrictCocycle_apply (z : RigidCocycle E G Z) (x : P ι (AlgebraicClosure F)) :
    restrictCocycle E z x = z.val.val (E.incl x) := rfl

theorem restrictCocycle_factor (z : RigidCocycle E G Z) :
    ∃ (i : Index F) (f : LevelPoints ι i (AlgebraicClosure F) →* G),
      restrictCocycle E z = f.comp (proj ι i _).toMonoidHom :=
  exists_factor_of_locallyConstant _ (z.property.1.comp_continuous E.incl.continuous)

variable (hZ : Z ≤ Subgroup.center G)

include hZ in
theorem restrictCocycle_smul (z : RigidCocycle E G Z) (σ : Gal(AlgebraicClosure F/F))
    (x : P ι (AlgebraicClosure F)) : restrictCocycle E z (σ • x) = σ • restrictCocycle E z x := by
  obtain ⟨e, rfl⟩ := E.surjective_proj σ
  have he : E.incl (E.proj e • x) * e = e * E.incl x := by
    rw [← E.conj_incl, inv_mul_cancel_right]
  have hx := congrArg z.val.val he
  rw [z.val.property, E.smul_def, E.proj_incl, one_smul, z.val.property, E.smul_def,
    ← (Subgroup.mem_center_iff.mp (hZ (z.property.2 _))) (z.val.val e)] at hx
  exact mul_left_cancel hx

include hZ in
theorem restrictCocycle_congr {z z' : RigidCocycle E G Z} (h : rigidSetoid E G Z z z') :
    restrictCocycle E z = restrictCocycle E z' := by
  obtain ⟨a, ha⟩ := h
  ext x
  rw [restrictCocycle_apply, restrictCocycle_apply, ha, E.smul_def, E.proj_incl, one_smul,
    mul_assoc, ← (Subgroup.mem_center_iff.mp (hZ (z.property.2 x))) a, inv_mul_cancel_left]

variable (ι Z) in
/-- The geometric point description of `Hom_F(P,Z)` for finite central `Z`. -/
def InvariantHom : Type _ :=
  {f : P ι (AlgebraicClosure F) →* G // IsLocallyConstant f ∧ (∀ x, f x ∈ Z) ∧
    ∀ (σ : Gal(AlgebraicClosure F/F)) x, f (σ • x) = σ • f x}

theorem InvariantHom.factor (f : InvariantHom ι Z) :
    ∃ (i : Index F) (g : LevelPoints ι i (AlgebraicClosure F) →* G),
      f.val = g.comp (proj ι i _).toMonoidHom ∧ (∀ y, g y ∈ Z) ∧
        ∀ (σ : Gal(AlgebraicClosure F/F)) y, g (σ • y) = σ • g y := by
  obtain ⟨i, g, hg⟩ := exists_factor_of_locallyConstant f.val f.property.1
  have he (x) : f.val x = g (proj ι i _ x) := DFunLike.congr_fun hg x
  refine ⟨i, g, hg, fun y => ?_, fun σ y => ?_⟩
  · obtain ⟨x, rfl⟩ := proj_surjective ι i y
    rw [← he]
    exact f.property.2.1 x
  · obtain ⟨x, rfl⟩ := proj_surjective ι i y
    rw [← proj_smul, ← he, ← he, f.property.2.2]

/-- Restriction on cohomology in (3.18). -/
def restriction : RigidH1 E G Z → InvariantHom ι Z :=
  Quotient.lift (fun z => ⟨restrictCocycle E z, z.property.1.comp_continuous E.incl.continuous,
    z.property.2, restrictCocycle_smul E hZ z⟩)
    fun _ _ h => Subtype.ext (restrictCocycle_congr E hZ h)

/-- Inflation of an ordinary continuous Galois cocycle. -/
def inflateCocycle (c : Cocycle Gal(AlgebraicClosure F/F) G) (hc : IsLocallyConstant c.val) :
    RigidCocycle E G Z :=
  ⟨⟨fun e => c.val (E.proj e), fun e e' => by
      change c.val (E.proj (e * e')) = c.val (E.proj e) * E.proj e • c.val (E.proj e')
      rw [map_mul, c.property]⟩,
    hc.comp_continuous E.proj.continuous, fun x => by
      change c.val (E.proj (E.incl x)) ∈ Z
      rw [E.proj_incl, cocycle_one]
      exact Z.one_mem⟩

/-- Inflation in (3.18), using a locally constant representative. -/
def inflation (x : LocallyConstantH1 Gal(AlgebraicClosure F/F) G) : RigidH1 E G Z :=
  RigidH1.mk E (inflateCocycle E (Classical.choose x.property) (Classical.choose_spec x.property).1)

theorem inflation_eq (x : LocallyConstantH1 Gal(AlgebraicClosure F/F) G)
    (c : Cocycle Gal(AlgebraicClosure F/F) G) (hc : IsLocallyConstant c.val)
    (hx : Quotient.mk (cohomologySetoid _ _) c = x.val) :
    inflation (Z := Z) E x = RigidH1.mk E (inflateCocycle E c hc) := by
  obtain ⟨a, ha⟩ := Quotient.exact ((Classical.choose_spec x.property).2.trans hx.symm)
  exact Quotient.sound ⟨a, fun e => ha (E.proj e)⟩

variable {G' : Type w'} [Group G'] [MulDistribMulAction Gal(AlgebraicClosure F/F) G']
  {Z' : Subgroup G'} (f : G →* G') (hf : ∀ (σ : Gal(AlgebraicClosure F/F)) g, f (σ • g) = σ • f g)
  (hfZ : ∀ g ∈ Z, f g ∈ Z')

/-- Applying a morphism of coefficient pairs to a cocycle. -/
def mapRigidCocycle (z : RigidCocycle E G Z) : RigidCocycle E G' Z' :=
  ⟨LocalDuality.mapCocycle f (fun e g => hf (E.proj e) g) z.val, z.property.1.comp f,
    fun x => hfZ _ (z.property.2 x)⟩

/-- Applying a morphism of coefficient pairs to classes. -/
def RigidH1.map : RigidH1 E G Z → RigidH1 E G' Z' :=
  Quotient.lift (fun z => RigidH1.mk E (mapRigidCocycle E f hf hfZ z)) fun z z' h => by
    obtain ⟨a, ha⟩ := h
    refine Quotient.sound ⟨f a, fun e => ?_⟩
    change f (z'.val.val e) = (f a)⁻¹ * f (z.val.val e) * E.proj e • f a
    rw [ha, map_mul, map_mul, map_inv, E.smul_def, hf]

end Langlands.Endoscopy.Rigid.Global

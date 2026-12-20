import Langlands.Endoscopy.Classification.MultiplicativeActionProof
import Langlands.Endoscopy.GenericIntertwining.NormalizedProductStatement
import Langlands.Endoscopy.GenericIntertwining.NormalizedIdentityStatement

/-! # Normalized operators of `Operators` realized in the generic intertwining model -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet
open scoped Classical

universe u v w i g r o a

namespace ParabolicModel

section Recast
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Type r} [AddCommGroup V] [Module ℂ V]

/-- Smooth induction from two subgroups with the same elements, for representations
that agree on common elements: the identity on functions. -/
def recast {P P' : Subgroup G} (hP : ∀ g, g ∈ P ↔ g ∈ P') {ρ : Representation ℂ P V}
    {ρ' : Representation ℂ P' V} (h : ∀ q : P', ρ' q = ρ ⟨q, (hP q).2 q.2⟩) :
    (Langlands.Induction.smoothInduced P ρ).IntertwiningMap
      (Langlands.Induction.smoothInduced P' ρ') where
  toLinearMap :=
    { toFun := fun f => ⟨⟨f.1.1, fun q x => by
          rw [h q]
          exact f.1.2 ⟨q, (hP q).2 q.2⟩ x⟩, by
          obtain ⟨K, hK⟩ := f.2
          refine ⟨K, fun k => ?_⟩
          have e := congrArg Subtype.val (hK k)
          exact Subtype.ext e⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  isIntertwining' := fun _ => rfl

@[simp] theorem recast_apply {P P' : Subgroup G} (hP : ∀ g, g ∈ P ↔ g ∈ P')
    {ρ : Representation ℂ P V} {ρ' : Representation ℂ P' V}
    (h : ∀ q : P', ρ' q = ρ ⟨q, (hP q).2 q.2⟩) (f) (x : G) :
    (recast hP h f).1.1 x = f.1.1 x := rfl

end Recast

variable {G M : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] [Group M] [TopologicalSpace M]

/-- A parabolic decomposition `P = M_D ⋉ N_D` of the generic intertwining model
realizing a parabolic model `A`: the same parabolic subgroup, a Levi isomorphism
compatible with the projection and the section, and the same normalizing character. -/
structure GenericModel (A : ParabolicModel G M) where
  D : GenericIntertwining.Parabolic G
  levi : M ≃* D.M
  mem : ∀ g : G, g ∈ A.P ↔ g ∈ D.P
  lift_eq : ∀ m : M, ((A.lift m : A.P) : G) = (levi m : G)
  project_eq : ∀ q : D.P, levi (A.project ⟨q, (mem q).2 q.2⟩) = D.split.projection q
  half_eq : ∀ q : D.P, D.half.toMonoidHom q = A.half.toMonoidHom ⟨q, (mem q).2 q.2⟩

namespace GenericModel
variable {A : ParabolicModel G M} (X : A.GenericModel)
    {V : Type r} [AddCommGroup V] [Module ℂ V]

/-- Sections of `I_P(σ)` as sections for the generic parabolic, when `τ ∘ levi = σ`. -/
def toD {σ : Representation ℂ M V} {τ : Representation ℂ X.D.M V}
    (h : ∀ m, τ (X.levi m) = σ m) : (A.ind σ).IntertwiningMap (X.D.ind τ) :=
  recast X.mem (fun q => by
    show (X.D.half.toMonoidHom q : ℂ) • τ (X.D.split.projection q) =
      (A.half.toMonoidHom ⟨q, (X.mem q).2 q.2⟩ : ℂ) • σ (A.project ⟨q, (X.mem q).2 q.2⟩)
    rw [X.half_eq q, ← X.project_eq q, h])

/-- Sections for the generic parabolic as sections of `I_P(σ)`, when `τ ∘ levi = σ`. -/
def fromD {σ : Representation ℂ M V} {τ : Representation ℂ X.D.M V}
    (h : ∀ m, τ (X.levi m) = σ m) : (X.D.ind τ).IntertwiningMap (A.ind σ) :=
  recast (fun g => (X.mem g).symm) (fun q => by
    have hq : (⟨q, (X.mem q).1 q.2⟩ : X.D.P) = ⟨(q : G), (X.mem q).1 q.2⟩ := rfl
    show (A.half.toMonoidHom q : ℂ) • σ (A.project q) =
      (X.D.half.toMonoidHom ⟨q, (X.mem q).1 q.2⟩ : ℂ) •
        τ (X.D.split.projection ⟨q, (X.mem q).1 q.2⟩)
    rw [X.half_eq, ← X.project_eq, h])

@[simp] theorem toD_eval {σ : Representation ℂ M V} {τ : Representation ℂ X.D.M V}
    (h : ∀ m, τ (X.levi m) = σ m) (f) (x : G) :
    X.D.eval τ (X.toD h f) x = f.1.1 x := rfl

@[simp] theorem fromD_apply {σ : Representation ℂ M V} {τ : Representation ℂ X.D.M V}
    (h : ∀ m, τ (X.levi m) = σ m) (f) (x : G) :
    (X.fromD h f).1.1 x = X.D.eval τ f x := rfl

/-- A representation of `M` carried to the generic Levi `M_D`. -/
abbrev rep (π : Representation ℂ M V) : Representation ℂ X.D.M V :=
  π.comp X.levi.symm.toMonoidHom

theorem rep_levi (π : Representation ℂ M V) (m : M) : X.rep π (X.levi m) = π m := by
  simp [rep]

/-- Two generic sections with the same values are equal. -/
theorem sections_ext {τ : Representation ℂ X.D.M V} {f f' : X.D.sections τ}
    (h : ∀ g, X.D.eval τ f g = X.D.eval τ f' g) : f = f' :=
  Subtype.ext (Subtype.ext (funext h))

end GenericModel

variable {A : ParabolicModel G M} {V : Type r} [AddCommGroup V] [Module ℂ V]

/-- The normalized operators `N w : I_P(π) → I_P(wπ)` of lifts indexed by `Ω`,
realized in the generic model as `κ_w L(w̃) ∘ R_{w̃⁻¹Pw̃|P}(π)` for one family of
same-Levi operators attached to every representation of `M_D` on the carrier of `π`. -/
structure GenericRealization (π : Representation ℂ M V) {Ω : Type*} (lifts : Ω → A.Lift)
    (N : ∀ w, (A.ind π).IntertwiningMap (A.ind (π.comp (lifts w).act.symm.toMonoidHom))) where
  model : A.GenericModel
  lift : Ω → GenericIntertwining.Lift model.D model.D
  rep_eq : ∀ w, (lift w).rep = (lifts w).rep
  family : ∀ σ : Representation ℂ model.D.M V, GenericIntertwining.SameLeviFamily model.D.M σ
  scalar : Ω → ℂ
  normalized_eq : ∀ w f g, (N w f).1.1 g =
    model.D.eval _ ((lift w).normalizedOperator (model.rep π) (family _) (scalar w)
      (model.toD (model.rep_levi π) f)) g

namespace GenericRealization
variable {π : Representation ℂ M V} {Ω : Type*} {lifts : Ω → A.Lift}
    {N : ∀ w, (A.ind π).IntertwiningMap (A.ind (π.comp (lifts w).act.symm.toMonoidHom))}
    (Z : GenericRealization π lifts N)

theorem levi_apply (w : Ω) (n : Z.model.D.M) :
    ((Z.lift w).levi n : G) = (Z.lift w).rep * n * (Z.lift w).rep⁻¹ := rfl

theorem lift_levi (w : Ω) (m : M) :
    (Z.lift w).levi (Z.model.levi m) = Z.model.levi ((lifts w).act m) := by
  apply Subtype.ext
  rw [Z.levi_apply, ← Z.model.lift_eq, ← Z.model.lift_eq, (lifts w).acts, Z.rep_eq]

/-- `w̃` acts on representations of `M_D` as `lifts w` acts on those of `M`. -/
theorem act_levi (w : Ω) {σ : Representation ℂ M V} {τ : Representation ℂ Z.model.D.M V}
    (h : ∀ m, τ (Z.model.levi m) = σ m) (m : M) :
    (Z.lift w).act τ (Z.model.levi m) = (σ.comp (lifts w).act.symm.toMonoidHom) m := by
  have e : (Z.lift w).levi.symm (Z.model.levi m) = Z.model.levi ((lifts w).act.symm m) := by
    apply (Z.lift w).levi.injective
    rw [ContinuousMulEquiv.apply_symm_apply, Z.lift_levi, ContinuousMulEquiv.apply_symm_apply]
  change τ ((Z.lift w).levi.symm (Z.model.levi m)) = σ ((lifts w).act.symm m)
  rw [e, h]

/-- Values of the generic normalized operator `κ L(x̃) ∘ R_{x̃⁻¹Dx̃|D}`. -/
theorem normalizedOperator_eval (x : GenericIntertwining.Lift Z.model.D Z.model.D)
    (τ : Representation ℂ Z.model.D.M V)
    (F : GenericIntertwining.SameLeviFamily Z.model.D.M τ) (κ : ℂ) (f) (g : G) :
    Z.model.D.eval (x.act τ) (x.normalizedOperator τ F κ f) g =
      κ • x.pullback.toParabolic.eval τ (F Z.model.D.toLevi x.pullback f) (x.rep⁻¹ * g) :=
  rfl

/-- The normalized operator `R_P(w, w'π)` on the translate `w'π`, defined by the same
family and the scalar `κ_w`. -/
def translateOp (w w' : Ω) :
    (A.ind (π.comp (lifts w').act.symm.toMonoidHom)).IntertwiningMap
      (A.ind ((π.comp (lifts w').act.symm.toMonoidHom).comp (lifts w).act.symm.toMonoidHom)) :=
  (Z.model.fromD (Z.act_levi w (Z.act_levi w' (Z.model.rep_levi π)))).comp
    (((Z.lift w).normalizedOperator ((Z.lift w').act (Z.model.rep π)) (Z.family _)
      (Z.scalar w)).comp (Z.model.toD (Z.act_levi w' (Z.model.rep_levi π))))

/-- Naturality of the family: `R_{Q'|Q}` commutes with every isomorphism of inducing
representations, applied pointwise. -/
def FamilyNatural : Prop :=
  ∀ (σ σ' : Representation ℂ Z.model.D.M V) (e : σ'.Equiv σ)
    (Q Q' : GenericIntertwining.LeviParabolic Z.model.D.M) (f : Q.toParabolic.sections σ') (g : G),
    Q'.toParabolic.eval σ (Z.family σ Q Q' (Q.toParabolic.map e f)) g =
      e (Q'.toParabolic.eval σ' (Z.family σ' Q Q' f) g)

theorem translateOp_apply (w w' : Ω) (f) (g : G) :
    (Z.translateOp w w' f).1.1 g =
      Z.model.D.eval _ ((Z.lift w).normalizedOperator ((Z.lift w').act (Z.model.rep π))
        (Z.family _) (Z.scalar w) (Z.model.toD (Z.act_levi w' (Z.model.rep_levi π)) f)) g :=
  rfl

/-- `N 1 = 1` from the identity specialization of the generic model. -/
theorem unit [One Ω] (hI : GenericIntertwining.NormalizedIdentityStatement.{g, r})
    (h1 : (Z.lift 1).rep = 1) (hκ : Z.scalar 1 = 1)
    (hQ : ∀ (Q : GenericIntertwining.LeviParabolic Z.model.D.M)
      (f : Q.toParabolic.sections (Z.model.rep π)), Z.family (Z.model.rep π) Q Q f = f)
    (f) (g : G) : (N 1 f).1.1 g = f.1.1 g := by
  have hN := Z.normalized_eq 1 f g
  rw [hκ] at hN
  exact (hN.trans (hI (Z.lift 1) (Z.model.rep π) (Z.family (Z.model.rep π)) h1 hQ
    (Z.model.toD (Z.model.rep_levi π) f) g)).trans (Z.model.toD_eval _ f g)

/-- The composition formula `N(ww') = R(w, w'π) ∘ N(w')` from the product formula
of the generic model, with `a = w̃'` and `b = w̃`. -/
theorem composes [Mul Ω] (hP : GenericIntertwining.NormalizedProductStatement.{g, r})
    (q : ∀ w w' : Ω, GenericIntertwining.LiftProduct (Z.lift w') (Z.lift w) (Z.lift (w * w')))
    (hM : (Z.family (Z.model.rep π)).Multiplicative)
    (hC : ∀ w' : Ω, GenericIntertwining.SameLeviFamily.Conjugates (Z.lift w')
      (Z.family (Z.model.rep π)) (Z.family ((Z.lift w').act (Z.model.rep π))))
    (hL : ∀ w w' : Ω, (q w w').LeftCocycle (q w w').transports_pullback
      (Z.lift w).transports_pullback (Z.lift (w * w')).transports_pullback
      (Z.model.rep π) (Z.scalar w') (Z.scalar w) (Z.scalar (w * w')))
    (w w' : Ω) (f) (g : G) :
    (N (w * w') f).1.1 g = (Z.translateOp w w' (N w' f)).1.1 g := by
  have hprod := hP (q w w') (Z.model.rep π) (Z.family (Z.model.rep π))
    (Z.family ((Z.lift w').act (Z.model.rep π))) (Z.scalar w') (Z.scalar w)
    (Z.scalar (w * w')) hM (hC w') (hL w w')
  have hstep : Z.model.toD (Z.act_levi w' (Z.model.rep_levi π)) (N w' f) =
      (Z.lift w').normalizedOperator (Z.model.rep π) (Z.family (Z.model.rep π)) (Z.scalar w')
        (Z.model.toD (Z.model.rep_levi π) f) :=
    Z.model.sections_ext fun y => Z.normalized_eq w' f y
  refine (Z.normalized_eq (w * w') f g).trans ?_
  refine (congrArg (fun T => Z.model.D.eval _ (T (Z.model.toD (Z.model.rep_levi π) f)) g)
    hprod).trans ?_
  refine Eq.trans ?_ (Z.translateOp_apply w w' (N w' f) g).symm
  exact congrArg (fun s => Z.model.D.eval _ ((Z.lift w).normalizedOperator
    ((Z.lift w').act (Z.model.rep π)) (Z.family _) (Z.scalar w) s) g) hstep.symm

/-- Naturality `N(w)(e ∘ f) = e ∘ R(w, w'π) f` for every isomorphism `e : w'π ≅ π`,
from the naturality of the family. -/
theorem natural (hF : Z.FamilyNatural) (w w' : Ω)
    (e : Representation.Equiv (π.comp (lifts w').act.symm.toMonoidHom) π) (f) (g : G) :
    (N w (ParabolicModel.inflate e.toIntertwiningMap f)).1.1 g =
      e ((Z.translateOp w w' f).1.1 g) := by
  have hσ := Z.act_levi w' (Z.model.rep_levi π)
  let eD : Representation.Equiv ((Z.lift w').act (Z.model.rep π)) (Z.model.rep π) :=
    Representation.Equiv.mk e.toLinearEquiv (fun n => by
      have hn : (Z.lift w').act (Z.model.rep π) n =
          (π.comp (lifts w').act.symm.toMonoidHom) (Z.model.levi.symm n) := by
        have h := hσ (Z.model.levi.symm n)
        rwa [MulEquiv.apply_symm_apply] at h
      rw [hn]
      exact e.isIntertwining' (Z.model.levi.symm n))
  have hsec : Z.model.toD (Z.model.rep_levi π) (ParabolicModel.inflate e.toIntertwiningMap f) =
      Z.model.D.toLevi.toParabolic.map eD (Z.model.toD hσ f) :=
    Z.model.sections_ext fun y => rfl
  have hnat := hF (Z.model.rep π) ((Z.lift w').act (Z.model.rep π)) eD Z.model.D.toLevi
    (Z.lift w).pullback (Z.model.toD hσ f) ((Z.lift w).rep⁻¹ * g)
  refine (Z.normalized_eq w _ g).trans ?_
  refine (Z.normalizedOperator_eval (Z.lift w) (Z.model.rep π) (Z.family _) (Z.scalar w) _ g).trans ?_
  refine (congrArg (fun s => Z.scalar w • (Z.lift w).pullback.toParabolic.eval (Z.model.rep π)
    (Z.family (Z.model.rep π) Z.model.D.toLevi (Z.lift w).pullback s) ((Z.lift w).rep⁻¹ * g))
    hsec).trans ?_
  refine (congrArg (Z.scalar w • ·) hnat).trans ?_
  exact (e.toLinearEquiv.map_smul _ _).symm

end GenericRealization
end ParabolicModel

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B} {R : D.Operators}
    {x : Key K} {p : B.Presentation x} {c : p.Class} [NonarchimedeanGroup (B.group x).X]

/-- A realization of the normalized operators `R_P(w, π_c)` of `R` in the generic model. -/
abbrev GenericRealization (R : D.Operators) (p : B.Presentation x) (c : p.Class) :=
  (R.model p).GenericRealization (R.linear.inducing p c) (R.lift p) (fun w => R.normalized p w c)

namespace GenericRealization
variable (Z : R.GenericRealization p c)

/-- The normalized operators on the Weyl translates defined by the realization. -/
def translates : R.Translates p c where
  op := ParabolicModel.GenericRealization.translateOp Z

/-- `R_P(1, π) = 1` from the identity specialization. -/
theorem normalizedUnit (hI : GenericIntertwining.NormalizedIdentityStatement.{g, r})
    (h1 : (Z.lift 1).rep = 1) (hκ : Z.scalar 1 = 1)
    (hQ : ∀ (Q : GenericIntertwining.LeviParabolic Z.model.D.M)
      (f : Q.toParabolic.sections (Z.model.rep (R.linear.inducing p c))),
      Z.family _ Q Q f = f) :
    R.NormalizedUnit p c :=
  ParabolicModel.GenericRealization.unit Z hI h1 hκ hQ

/-- The composition formula from the product formula of the generic model. -/
theorem translates_composes (hP : GenericIntertwining.NormalizedProductStatement.{g, r})
    (q : ∀ w w' : p.Weyl,
      GenericIntertwining.LiftProduct (Z.lift w') (Z.lift w) (Z.lift (w * w')))
    (hM : (Z.family (Z.model.rep (R.linear.inducing p c))).Multiplicative)
    (hC : ∀ w' : p.Weyl, GenericIntertwining.SameLeviFamily.Conjugates (Z.lift w')
      (Z.family (Z.model.rep (R.linear.inducing p c)))
      (Z.family ((Z.lift w').act (Z.model.rep (R.linear.inducing p c)))))
    (hL : ∀ w w' : p.Weyl, (q w w').LeftCocycle (q w w').transports_pullback
      (Z.lift w).transports_pullback (Z.lift (w * w')).transports_pullback
      (Z.model.rep (R.linear.inducing p c)) (Z.scalar w') (Z.scalar w) (Z.scalar (w * w'))) :
    Z.translates.Composes :=
  ParabolicModel.GenericRealization.composes Z hP q hM hC hL

/-- Naturality from the naturality of the family. -/
theorem translates_natural (hF : ParabolicModel.GenericRealization.FamilyNatural Z) :
    Z.translates.Natural :=
  ParabolicModel.GenericRealization.natural Z hF

/-- KMSW Lemma 2.5.3 for `R` at `p, c` from the generic model: the identity and
product specializations, the same-Levi inputs, the Lemma A.6.1 scalars, naturality
of the family and multiplicativity of the paired extensions. -/
theorem exists_action (hI : GenericIntertwining.NormalizedIdentityStatement.{g, r})
    (hP : GenericIntertwining.NormalizedProductStatement.{g, r})
    (h1 : (Z.lift 1).rep = 1) (hκ : Z.scalar 1 = 1)
    (hQ : ∀ (Q : GenericIntertwining.LeviParabolic Z.model.D.M)
      (f : Q.toParabolic.sections (Z.model.rep (R.linear.inducing p c))),
      Z.family _ Q Q f = f)
    (q : ∀ w w' : p.Weyl,
      GenericIntertwining.LiftProduct (Z.lift w') (Z.lift w) (Z.lift (w * w')))
    (hM : (Z.family (Z.model.rep (R.linear.inducing p c))).Multiplicative)
    (hC : ∀ w' : p.Weyl, GenericIntertwining.SameLeviFamily.Conjugates (Z.lift w')
      (Z.family (Z.model.rep (R.linear.inducing p c)))
      (Z.family ((Z.lift w').act (Z.model.rep (R.linear.inducing p c)))))
    (hL : ∀ w w' : p.Weyl, (q w w').LeftCocycle (q w w').transports_pullback
      (Z.lift w).transports_pullback (Z.lift (w * w')).transports_pullback
      (Z.model.rep (R.linear.inducing p c)) (Z.scalar w') (Z.scalar w) (Z.scalar (w * w')))
    (hF : ParabolicModel.GenericRealization.FamilyNatural Z)
    (hE : R.ExtensionMultiplicative p c) :
    ∃ ρ : p.Normalizer →* Module.End ℂ (R.Space p c),
      ∀ u : p.Word, (R.selfMap p u c).toLinearMap = ρ (p.word u) :=
  multiplicativeAction.{u,v,w,i,g,r,o,a} R p c (Z.normalizedUnit hI h1 hκ hQ)
    ⟨Z.translates, Z.translates_natural hF, Z.translates_composes hP q hM hC hL⟩ hE

end GenericRealization
end PacketTable.Transfers.Operators
end Langlands.Endoscopy.Classification

import Langlands.Group.CoprimeNilpotentOrbit
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.KernelSquareTransport
import Langlands.GroupScheme.Rational.SplitUnipotentQuotientHomLift
import Langlands.GroupScheme.Rational.SplitUnipotentStableVectorProof
import Langlands.GroupScheme.Rational.TorusUnipotentLiftConjugacy
import Langlands.GroupScheme.Rational.UnipotentPointsExponent
import Langlands.GroupScheme.SplitUnipotentAffineTorsorProof

/-! # Equivariant torus lifts through smooth unipotent quotients -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable {k : Type u} [Field k]
    {T E Q : GroupScheme (Spec (CommRingCat.of k))}
    {Θ : Type u} [Group Θ]

/-- A lift through a quotient with compatibility for the two prescribed actions. -/
structure EquivariantQuotientLift (q : E ⟶ Q) (i : T ⟶ Q)
    (θT : Θ →* Aut T) (θE : Θ →* Aut E) where
  hom : T ⟶ E
  comp_eq : hom ≫ q = i
  equivariant (t : Θ) : (θT t).asIso.hom ≫ hom = hom ≫ (θE t).asIso.hom

/-- A lift of a closed inclusion is closed when the quotient is separated. -/
theorem EquivariantQuotientLift.isClosedSubgroup {q : E ⟶ Q} {i : T ⟶ Q}
    {θT : Θ →* Aut T} {θE : Θ →* Aut E} (s : EquivariantQuotientLift q i θT θE)
    [IsSeparated q.hom.hom.left] (hi : IsClosedSubgroup i) : IsClosedSubgroup s.hom := by
  have : IsClosedImmersion (s.hom.hom.hom.left ≫ q.hom.hom.left) := by
    change IsClosedSubgroup (s.hom ≫ q)
    rw [s.comp_eq]
    exact hi
  exact IsClosedImmersion.of_comp _ q.hom.hom.left

private def pointsMulAut {G : GroupScheme (Spec (CommRingCat.of k))} (e : G ≅ G) :
    MulAut (rationalPoints G) where
  toFun := rationalPoints.map e.hom
  invFun := rationalPoints.map e.inv
  left_inv x := by
    change (x ≫ e.hom.hom.hom) ≫ e.inv.hom.hom = x
    rw [Category.assoc, ← Grp.comp_hom_hom, e.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
  right_inv x := by
    change (x ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = x
    rw [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  map_mul' := map_mul (rationalPoints.map e.hom)

private def homAction (θT : Θ →* Aut T) (θE : Θ →* Aut E) :
    Θ →* Function.End (T ⟶ E) where
  toFun t l := (θT t).asIso.inv ≫ l ≫ (θE t).asIso.hom
  map_one' := funext fun l => by
    change (θT 1).asIso.inv ≫ l ≫ (θE 1).asIso.hom = l
    rw [map_one, map_one, Aut.one_asIso, Aut.one_asIso, Iso.refl_inv, Iso.refl_hom,
      Category.comp_id, Category.id_comp]
  map_mul' s t := funext fun l => by
    change (θT (s * t)).asIso.inv ≫ l ≫ (θE (s * t)).asIso.hom =
      (θT s).asIso.inv ≫ ((θT t).asIso.inv ≫ l ≫ (θE t).asIso.hom) ≫ (θE s).asIso.hom
    simp only [map_mul, Aut.mul_asIso, Iso.trans_inv, Iso.trans_hom, Category.assoc]

@[instance_reducible]
private def kernelConjugationAction (q : E ⟶ Q) :
    MulAction (rationalPoints (kernel q)) (T ⟶ E) where
  smul a l := l ≫ (E.innerIso (rationalPoints.map (kernelι q) a)).hom
  one_smul l := by
    change l ≫ (E.innerIso (rationalPoints.map (kernelι q) 1)).hom = l
    rw [map_one, innerIso_one_hom, Category.comp_id]
  mul_smul a b l := by
    change l ≫ (E.innerIso (rationalPoints.map (kernelι q) (a * b))).hom =
      (l ≫ (E.innerIso (rationalPoints.map (kernelι q) b)).hom) ≫
        (E.innerIso (rationalPoints.map (kernelι q) a)).hom
    rw [map_mul, innerIso_mul_hom, Category.assoc]

set_option maxHeartbeats 1000000 in
/-- In positive characteristic a finite group of order prime to the characteristic
has an equivariant torus lift through a smooth surjective map with smooth connected
unipotent kernel over a perfect field. -/
theorem IsTorus.nonempty_equivariantQuotientLift [PerfectField k]
    [IsAffineHom E.X.hom] [IsAffineHom Q.X.hom] [Finite Θ]
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp : ¬ p ∣ Nat.card Θ)
    (q : E ⟶ Q) [Smooth q.hom.hom.left] [Surjective q.hom.hom.left]
    (hconn : ConnectedSpace (kernel q).X.left) (hunip : IsUnipotent (kernel q))
    (i : T ⟶ Q) (hT : IsTorus T)
    (θT : Θ →* Aut T) (θE : Θ →* Aut E) (θQ : Θ →* Aut Q)
    (hi : ∀ t, (θT t).asIso.hom ≫ i = i ≫ (θQ t).asIso.hom)
    (hq : ∀ t, (θE t).asIso.hom ≫ q = q ≫ (θQ t).asIso.hom) :
    Nonempty (EquivariantQuotientLift q i θT θE) := by
  let : Smooth (kernel q).X.hom :=
    MorphismProperty.of_isPullback (kernel_isPullback_scheme q) inferInstance
  let : IsClosedImmersion (kernelι q).hom.hom.left := kernelι_isClosedImmersion q
  let : IsAffineHom (kernel q).X.hom := by
    rw [← Over.w (kernelι q).hom.hom]
    infer_instance
  let : ConnectedSpace (kernel q).X.left := hconn
  have hsplit : RelativeRoot.IsSplitUnipotent (kernel q) :=
    perfectFieldUnipotentSplit k (kernel q) hconn hunip
  have hquot : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (kernelι q)) q :=
    ⟨inferInstance, inferInstance, inferInstance, rfl⟩
  obtain ⟨l, hl⟩ := hT.exists_splitUnipotentQuotientHomLift
    (kernelι q) q hquot hunip hsplit RelativeRoot.splitUnipotentStableVectorSubgroup i
  let := kernelConjugationAction (T := T) q
  let ρ := homAction θT θE
  let φ (t : Θ) : MulAut (rationalPoints (kernel q)) :=
    pointsMulAut (kernelSquareIso q q (θE t).asIso (θQ t).asIso (hq t))
  have hφ (t : Θ) (a : rationalPoints (kernel q)) :
      rationalPoints.map (θE t).asIso.hom (rationalPoints.map (kernelι q) a) =
        rationalPoints.map (kernelι q) (φ t a) := by
    change (a ≫ (kernelι q).hom.hom) ≫ (θE t).asIso.hom.hom.hom =
      (a ≫ (kernelSquareIso q q (θE t).asIso (θQ t).asIso (hq t)).hom.hom.hom) ≫
        (kernelι q).hom.hom
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom,
      kernelSquareIso_hom_ι]
  have hcompat (t : Θ) (a : rationalPoints (kernel q)) (s : T ⟶ E) :
      ρ t (a • s) = φ t a • ρ t s := by
    change (θT t).asIso.inv ≫ (s ≫ (E.innerIso (rationalPoints.map (kernelι q) a)).hom) ≫
      (θE t).asIso.hom =
      ((θT t).asIso.inv ≫ s ≫ (θE t).asIso.hom) ≫
        (E.innerIso (rationalPoints.map (kernelι q) (φ t a))).hom
    simp only [Category.assoc]
    rw [innerIso_hom_comp, ← rationalPoints.map_apply, hφ]
  have hstable (t : Θ) : ∃ a : rationalPoints (kernel q), ρ t l = a • l := by
    have hlt : ρ t l ≫ q = i := by
      change ((θT t).asIso.inv ≫ l ≫ (θE t).asIso.hom) ≫ q = i
      simp only [Category.assoc]
      rw [hq, ← Category.assoc l, hl, ← hi, Iso.inv_hom_id_assoc]
    let a := QuotientHomCocycle.splitUnipotentTorusConjugator
      RelativeRoot.splitUnipotentStableVectorSubgroup RelativeRoot.torusVectorActionLinearization
      splitUnipotentAffineTorsorStatement (kernelι q) q rfl hunip hsplit
      l (ρ t l) (hl.trans hlt.symm) hT
    exact ⟨a, (QuotientHomCocycle.splitUnipotentTorusConjugator_conjugates
      RelativeRoot.splitUnipotentStableVectorSubgroup RelativeRoot.torusVectorActionLinearization
      splitUnipotentAffineTorsorStatement (kernelι q) q rfl hunip hsplit
      l (ρ t l) (hl.trans hlt.symm) hT).symm⟩
  obtain ⟨r, hr⟩ := exists_hasUniformPowerExponent_of_isUnipotent p hunip
  let : Group.IsNilpotent (rationalPoints (kernel q)) :=
    isNilpotent_points_of_isUnipotent hunip _
  have hcop : Nat.Coprime (Nat.card Θ) (p ^ r) :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp).symm.pow_right r
  obtain ⟨a, ha⟩ := Langlands.Group.CoprimeNilpotentCocycle.exists_fixed_in_orbit
    (hr _) hcop φ ρ hcompat l hstable
  refine ⟨⟨a • l, ?_, ?_⟩⟩
  · have hqa : rationalPoints.map (kernelι q) a ≫ q.hom.hom = 1 :=
      (kernelPointsEquiv q _ a).property
    change (l ≫ (E.innerIso (rationalPoints.map (kernelι q) a)).hom) ≫ q = i
    rw [Category.assoc, innerIso_hom_comp, hqa, innerIso_one_hom, Category.comp_id, hl]
  · intro t
    have ht := ha t
    change (θT t).asIso.inv ≫ (a • l) ≫ (θE t).asIso.hom = a • l at ht
    rw [Iso.inv_comp_eq] at ht
    exact ht.symm

end Langlands.GroupScheme

import Langlands.AlgebraicGeometry.HenselianFiniteFixedPointLifting
import Langlands.GroupScheme.HomScheme.AffineTest
import Langlands.GroupScheme.HomScheme.HenselianSplitSourceLifting
import Langlands.GroupScheme.Torus.ConnectedHomRigidity
import Langlands.GroupScheme.Torus.LocalSpecialization

/-! # Equivariant lifting of closed split-torus homomorphisms -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.HomScheme

section Action

variable {S : Scheme.{u}} {H G : GroupScheme S} {M : Over S}
  {i : RelativeHom H G M} (hi : IsUniversal i) {Θ : Type u} [Group Θ]
  (α : Θ →* Aut H) (β : Θ →* Aut G)

private def translateParameter (t : Θ) : M ⟶ M :=
  ((hi M).surjective (transport (α t).asIso.symm (β t).asIso i)).choose

private theorem evaluate_translateParameter (t : Θ) :
    evaluate (translateParameter hi α β t) i =
      transport (α t).asIso.symm (β t).asIso i :=
  ((hi M).surjective (transport (α t).asIso.symm (β t).asIso i)).choose_spec

private theorem evaluate_comp_translateParameter {T : Over S} (a : T ⟶ M) (t : Θ) :
    evaluate (a ≫ translateParameter hi α β t) i =
      transport (α t).asIso.symm (β t).asIso (evaluate a i) := by
  rw [evaluate_comp, evaluate_translateParameter, evaluate_transport]

private theorem translateParameter_one : translateParameter hi α β 1 = 𝟙 M := by
  apply (hi M).injective
  change evaluate (translateParameter hi α β 1) i = evaluate (𝟙 M) i
  rw [evaluate_translateParameter, evaluate_id]
  simp [transport, Aut.one_asIso]

private theorem translateParameter_mul (s t : Θ) :
    translateParameter hi α β (s * t) =
      translateParameter hi α β t ≫ translateParameter hi α β s := by
  apply (hi M).injective
  change evaluate (translateParameter hi α β (s * t)) i =
    evaluate (translateParameter hi α β t ≫ translateParameter hi α β s) i
  rw [evaluate_translateParameter hi α β (s * t), evaluate_comp_translateParameter,
    evaluate_translateParameter]
  simp only [transport, map_mul, Aut.mul_asIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Functor.map_comp, Category.assoc]

/-- Source and target automorphisms act on the universal Hom parameter scheme. -/
def parameterAction : Θ →* Aut M where
  toFun t := Aut.of
    { hom := translateParameter hi α β t
      inv := translateParameter hi α β t⁻¹
      hom_inv_id := by rw [← translateParameter_mul, inv_mul_cancel, translateParameter_one]
      inv_hom_id := by rw [← translateParameter_mul, mul_inv_cancel, translateParameter_one] }
  map_one' := Aut.ext (Iso.ext (translateParameter_one hi α β))
  map_mul' s t := Aut.ext (Iso.ext (translateParameter_mul hi α β s t))

/-- A fixed parameter is exactly an equivariant homomorphism on the test scheme. -/
theorem parameterAction_fixed_iff {T : Over S} (a : T ⟶ M) (t : Θ) :
    a ≫ (parameterAction hi α β t).asIso.hom = a ↔
      (baseChange T.hom).map (α t).asIso.hom ≫ evaluate a i =
        evaluate a i ≫ (baseChange T.hom).map (β t).asIso.hom := by
  rw [← (hi T).injective.eq_iff]
  change evaluate (a ≫ translateParameter hi α β t) i = evaluate a i ↔ _
  rw [evaluate_comp_translateParameter]
  let e := (baseChange T.hom).mapIso (α t).asIso
  change e.inv ≫ (evaluate a i ≫ (baseChange T.hom).map (β t).asIso.hom) = evaluate a i ↔
    e.hom ≫ evaluate a i = evaluate a i ≫ (baseChange T.hom).map (β t).asIso.hom
  rw [Iso.inv_comp_eq, eq_comm]

end Action

/-- An equivariant closed immersion from the residue fibre of a split torus
lifts equivariantly as a closed immersion over the Henselian base. -/
def EquivariantClosedSplitSourceLiftingStatement : Prop :=
  ∀ {R k Θ : Type u} [CommRing R] [IsNoetherianRing R] [HenselianLocalRing R]
    [Field k] [Algebra R k] [Group Θ] [Fintype Θ],
    Function.Surjective (algebraMap R k) → IsUnit (Fintype.card Θ : R) →
    ∀ (H G : GroupScheme (Spec (CommRingCat.of R))) [Smooth G.X.hom] [IsAffineHom G.X.hom],
      IsSplitTorus H → ∀ (α : Θ →* Aut H) (β : Θ →* Aut G),
      let F := baseChange (Spec.algebraMap R k)
      ∀ (i₀ : F.obj H ⟶ F.obj G), IsClosedSubgroup i₀ →
        (∀ t, F.map (α t).asIso.hom ≫ i₀ = i₀ ≫ F.map (β t).asIso.hom) →
        ∃ j : H ⟶ G, IsClosedSubgroup j ∧ F.map j = i₀ ∧
          ∀ t, (α t).asIso.hom ≫ j = j ≫ (β t).asIso.hom

theorem equivariantClosedSplitSourceLifting : EquivariantClosedSplitSourceLiftingStatement.{u} := by
  intro R k Θ _ _ _ _ _ _ _ hk hn H G _ _ hH α β
  dsimp only
  intro i₀ hi₀ hi₀eq
  let S := Spec (CommRingCat.of R)
  let c := Spec.algebraMap R k
  obtain ⟨M, i, hi, hM⟩ := smoothSplitSourceRepresentability S H G hH
  let : Smooth M.hom := hM
  obtain ⟨b, hb⟩ := (hi (Over.mk c)).surjective i₀
  change evaluate b i = i₀ at hb
  have hbeq (t : Θ) : b ≫ (parameterAction hi α β t).asIso.hom = b := by
    apply (parameterAction_fixed_iff hi α β b t).2
    rw [hb]
    exact hi₀eq t
  obtain ⟨s, hs, hseq⟩ :=
    Langlands.AlgebraicGeometry.HenselianFiniteFixedPointLifting.exists_fixed_section
      hk hn M (parameterAction hi α β) b hbeq
  let m := evaluate s i
  let eH := baseChangeIdIso H
  let eG := baseChangeIdIso G
  let j := eH.inv ≫ m ≫ eG.hom
  let r : Over.mk c ⟶ Over.mk (𝟙 S) := Over.homMk c (Category.comp_id _)
  have hj : (baseChange c).map j = i₀ := calc
    _ = evaluate r m := (evaluate_identityBase m (Over.mk c)).symm
    _ = evaluate (r ≫ s) i := (evaluate_comp r s i).symm
    _ = _ := by rw [show r ≫ s = b from hs]; exact hb
  have hclosed : IsClosedSubgroup j := by
    have hj₀ : IsClosedSubgroup ((baseChange c).map j) := hj ▸ hi₀
    obtain ⟨V, q, hq, x, hx, hjq⟩ := exists_open_isClosedImmersion_baseChange hH j k c hj₀
    let : IsOpenImmersion q := hq
    have hc : c (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint R := by
      apply PrimeSpectrum.ext
      change Ideal.comap (algebraMap R k) (IsLocalRing.maximalIdeal k) =
        IsLocalRing.maximalIdeal R
      rw [IsLocalRing.maximalIdeal_eq_bot]
      exact IsLocalRing.ker_eq_maximalIdeal _ hk
    let : IsIso q := TorusLocalSpecialization.isIso_openImmersion_of_closedPoint_mem q
      ⟨x (IsLocalRing.closedPoint k), by
        have he := congrArg (fun p : Spec (CommRingCat.of k) ⟶ S =>
          p (IsLocalRing.closedPoint k)) hx
        exact he.trans hc⟩
    exact TorusLocalSpecialization.isClosedSubgroup_of_isIso_baseChange q j hjq
  refine ⟨j, hclosed, hj, ?_⟩
  intro t
  have hm := (parameterAction_fixed_iff hi α β s t).1 (hseq t)
  let e : baseChange (𝟙 S) ≅ 𝟭 (GroupScheme S) :=
    Functor.mapGrpNatIso Over.pullbackId ≪≫ Functor.mapGrpIdIso
  have hα := e.inv.naturality (α t).asIso.hom
  have hβ := e.hom.naturality (β t).asIso.hom
  change (α t).asIso.hom ≫ eH.inv = eH.inv ≫ (baseChange (𝟙 S)).map (α t).asIso.hom at hα
  change (baseChange (𝟙 S)).map (β t).asIso.hom ≫ eG.hom = eG.hom ≫ (β t).asIso.hom at hβ
  calc
    (α t).asIso.hom ≫ j =
        eH.inv ≫ ((baseChange (𝟙 S)).map (α t).asIso.hom ≫ m) ≫ eG.hom := by
      dsimp only [j]
      rw [← Category.assoc, hα]
      simp only [Category.assoc]
    _ = eH.inv ≫ (m ≫ (baseChange (𝟙 S)).map (β t).asIso.hom) ≫ eG.hom :=
      congrArg (fun f => eH.inv ≫ f ≫ eG.hom) hm
    _ = j ≫ (β t).asIso.hom := by simp only [j, Category.assoc, hβ]

private theorem splitTorus_baseChange_aut_bijective {S : Scheme.{u}} [PreconnectedSpace S]
    {k : Type u} [Field k] (c : Spec (CommRingCat.of k) ⟶ S) (I : Type u) [Fintype I] :
    Function.Bijective ((baseChange c).mapAut (splitTorus S I)) := by
  classical
  constructor
  · intro σ τ h
    apply Aut.ext
    apply Iso.ext
    exact splitTorus.hom_eq_of_field_baseChange c (congrArg (fun e => e.asIso.hom) h)
  · intro σ
    let d := splitTorus.baseChangeIso c I
    let e := d.symm ≪≫ σ.asIso ≪≫ d
    refine ⟨Aut.of (splitTorus.fieldAutomorphismExtension k I S e), ?_⟩
    apply Aut.ext
    apply Iso.ext
    change (baseChange c).map (splitTorus.fieldAutomorphismExtension k I S e).hom = σ.asIso.hom
    have h := splitTorus.fieldAutomorphismExtension_baseChange k I S e c
    have h' := congrArg (fun f => d.hom ≫ f ≫ d.inv) h
    simpa only [e, d, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Category.comp_id] using h'

/-- An equivariant closed embedding of a split torus over the residue field lifts
to a closed split torus with an integral action and equivariant residue identification. -/
theorem exists_equivariant_closed_torus_lift
    {R k Θ : Type u} [CommRing R] [IsNoetherianRing R] [HenselianLocalRing R]
    [Field k] [Algebra R k] [Group Θ] [Fintype Θ]
    (hk : Function.Surjective (algebraMap R k)) (hn : IsUnit (Fintype.card Θ : R))
    (G : GroupScheme (Spec (CommRingCat.of R))) [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (T₀ : GroupScheme (Spec (CommRingCat.of k))) (hT₀ : IsSplitTorus T₀)
    (β : Θ →* Aut G) (α₀ : Θ →* Aut T₀)
    (i₀ : T₀ ⟶ (baseChange (Spec.algebraMap R k)).obj G) (hi₀ : IsClosedSubgroup i₀)
    (hi₀eq : ∀ t, (α₀ t).asIso.hom ≫ i₀ =
      i₀ ≫ (baseChange (Spec.algebraMap R k)).map (β t).asIso.hom) :
    ∃ (T : GroupScheme (Spec (CommRingCat.of R))) (_ : IsSplitTorus T)
      (α : Θ →* Aut T) (q : (baseChange (Spec.algebraMap R k)).obj T ≅ T₀) (j : T ⟶ G),
      IsClosedSubgroup j ∧ (baseChange (Spec.algebraMap R k)).map j = q.hom ≫ i₀ ∧
      (∀ t, (baseChange (Spec.algebraMap R k)).map (α t).asIso.hom ≫ q.hom =
        q.hom ≫ (α₀ t).asIso.hom) ∧
      ∀ t, (α t).asIso.hom ≫ j = j ≫ (β t).asIso.hom := by
  let S := Spec (CommRingCat.of R)
  let c := Spec.algebraMap R k
  have : PreconnectedSpace S := by
    apply preconnectedSpace_of_forall_constant
    intro f hf x y
    exact ((IsLocalRing.specializes_closedPoint x).map hf).eq.trans
      ((IsLocalRing.specializes_closedPoint y).map hf).eq.symm
  obtain ⟨I, hI, ⟨e₀⟩⟩ := hT₀
  let : Finite I := hI
  let : Fintype I := Fintype.ofFinite I
  let T := splitTorus S I
  let q := splitTorus.baseChangeIso c I ≪≫ e₀.symm
  let E := MulEquiv.ofBijective ((baseChange c).mapAut T) (splitTorus_baseChange_aut_bijective c I)
  let α := E.symm.toMonoidHom.comp ((Aut.autMulEquivOfIso q.symm).toMonoidHom.comp α₀)
  have hα (t : Θ) : (baseChange c).map (α t).asIso.hom ≫ q.hom =
      q.hom ≫ (α₀ t).asIso.hom := by
    have h := E.apply_symm_apply (Aut.autMulEquivOfIso q.symm (α₀ t))
    have he := congrArg (fun e => e.asIso.hom) h
    change (baseChange c).map (α t).asIso.hom = q.hom ≫ (α₀ t).asIso.hom ≫ q.inv at he
    rw [he]
    simp
  have hq (t : Θ) : (baseChange c).map (α t).asIso.hom ≫ (q.hom ≫ i₀) =
      (q.hom ≫ i₀) ≫ (baseChange c).map (β t).asIso.hom := by
    rw [← Category.assoc, hα, Category.assoc, hi₀eq, Category.assoc]
  obtain ⟨j, hj, hj₀, hjeq⟩ := equivariantClosedSplitSourceLifting hk hn T G
    (isSplitTorus_splitTorus I) α β (q.hom ≫ i₀) (hi₀.iso_comp q) hq
  exact ⟨T, isSplitTorus_splitTorus I, α, q, j, hj, hj₀, hα, hjeq⟩

end Langlands.GroupScheme.HomScheme

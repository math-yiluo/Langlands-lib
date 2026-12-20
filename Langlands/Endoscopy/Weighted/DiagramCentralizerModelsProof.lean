import Langlands.Endoscopy.Weighted.DiagramCentralizerModels
import Langlands.Endoscopy.Weighted.LeviIntersectionProof
import Langlands.Endoscopy.Weighted.GeometricFixedCosetProof
import Langlands.Geometry.Building.ReductiveModelTorusProof
import Langlands.GroupScheme.IntegralModel.GenericRigidity
import Langlands.GroupScheme.IntegralModel.TorusModelFibrewiseMaximal
import Langlands.GroupScheme.RelativeLevi.ParabolicClosedProof

/-! # A common integral torus for the two connected centralizers -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme FixedLeviCentralizerProof CentralizerModelReduction Langlands.Geometry.Building

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace DiagramCentralizerModels

section Field

variable {F : Type u} [Field F] {M L L₀ : GroupScheme (Spec (CommRingCat.of F))}
  {α : Aut M} {k : L ⟶ M} {k₀ : L₀ ⟶ M}

private theorem mono_fixed (hk : IsConnectedFixed α k) : Mono k.hom.hom := by
  obtain ⟨-, C, c, j, hc, hj, rfl⟩ := hk
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  have : Mono c.hom.hom := hc.1
  rw [Grp.comp_hom_hom]
  infer_instance

/-- Two presentations of the connected fixed subgroup agree over the ambient group. -/
private theorem fixed_iso (h₀ : IsConnectedFixed α k₀) (hk : IsConnectedFixed α k) :
    ∃ e : L₀ ≅ L, e.hom ≫ k = k₀ := by
  have : ConnectedSpace L₀.X.left := h₀.1
  have : ConnectedSpace L.X.left := hk.1
  have : Mono k₀.hom.hom := mono_fixed h₀
  have : Mono k.hom.hom := mono_fixed hk
  obtain ⟨a, ha⟩ := exists_lift_of_isConnectedFixed hk k₀ (comp_hom_eq_of_isConnectedFixed h₀)
  obtain ⟨b, hb⟩ := exists_lift_of_isConnectedFixed h₀ k (comp_hom_eq_of_isConnectedFixed hk)
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · apply eq_of_comp_eq_of_mono k₀
    rw [Category.assoc, hb, ha, Category.id_comp]
  · apply eq_of_comp_eq_of_mono k
    rw [Category.assoc, ha, hb, Category.id_comp]

open CategoryTheory.MonoidalCategory in
/-- Replacing the source of the Levi embedding leaves the unipotent radical unchanged. -/
private theorem levi_iso_comp {Q : GroupScheme (Spec (CommRingCat.of F))} {l : L₀ ⟶ Q}
    (hl : IsRelativeLeviSubgroup l) (e : L ≅ L₀) (hL : Smooth L.X.hom) :
    IsRelativeLeviSubgroup (e.hom ≫ l) := by
  obtain ⟨U, r, hr, hmul⟩ := hl.exists_unipotentRadical
  refine ⟨hl.isClosedSubgroup.iso_comp e, hL, U, r, hr, ?_⟩
  have hm : subgroupMultiplication (e.hom ≫ l) r =
      (e.hom.hom.hom ▷ U.X) ≫ subgroupMultiplication l r := by
    simp only [subgroupMultiplication, Grp.comp_hom_hom, MonObj.comp_mul,
      CartesianMonoidalCategory.whiskerRight_fst_assoc,
      CartesianMonoidalCategory.whiskerRight_snd_assoc]
  have : IsIso e.hom.hom.hom := (inferInstance : IsIso ((Grp.forget _).mapIso e).hom)
  rw [hm]
  infer_instance

end Field

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A closed map of models gives both intersection identities. -/
private theorem intersected [CharZero F] {D G : GroupScheme (Spec (CommRingCat.of F))} {i : D ⟶ G}
    {N : LocalFieldIntegralModel F D} {M : LocalFieldIntegralModel F G}
    (hN : IsReductive N.group) (e : N.Hom M i) (he : IsClosedSubgroup e.hom) :
    IsIntersectedModel i N M :=
  ⟨hN, ⟨e, he⟩, e.integralPoints_eq_comap he, unramifiedUnit_eq_comap M N e he⟩

/-- Factor a closed map into the ambient model through a closed submodel when the
factorization is given on the generic fibre. -/
private theorem closed_lift {D G L : GroupScheme (Spec (CommRingCat.of F))}
    {i : D ⟶ G} {f : L ⟶ D} {g : L ⟶ G} {N : LocalFieldIntegralModel F L}
    {R : LocalFieldIntegralModel F D} {M : LocalFieldIntegralModel F G}
    (a : R.Hom M i) (ha : IsClosedSubgroup a.hom)
    (b : N.Hom M g) (hb : IsClosedSubgroup b.hom) (hf : f ≫ i = g) :
    ∃ c : N.Hom R f, IsClosedSubgroup c.hom := by
  subst g
  have : IsClosedImmersion a.hom.hom.hom.left := ha
  obtain ⟨c⟩ := exists_hom_of_isClosedImmersion a f b
  have h : c.hom ≫ a.hom = b.hom := (c.comp a).hom_eq b
  exact ⟨c, IsClosedSubgroup.of_comp ha (by rwa [h])⟩

attribute [local instance] twistedLeviTopology

variable {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
  {T : TwistedLeviModel B U m} {H : Type w} [Group H] [TopologicalSpace H]
  {i : rationalPoints G →* H} {j : X → H}

/-- The adjoint action preserves a parabolic in which the original map `m` is the Levi. -/
private theorem stable_parabolic (P : CentralizerPoint T i j)
    (hm : m ≫ P.adjoint.hom = P.leviAdjoint.asIso.hom ≫ m) :
    ∃ (Q : GroupScheme (Spec (CommRingCat.of F))) (p : Q ⟶ G) (l : M ⟶ Q) (δ : Q ≅ Q),
      IsRelativeParabolicSubgroup p ∧ IsRelativeLeviSubgroup l ∧ l ≫ p = m ∧
      p ≫ P.adjoint.hom = δ.hom ≫ p ∧ l ≫ δ.hom = P.leviAdjoint.asIso.hom ≫ l := by
  let b := Spec.algebraMap (↥𝒪[F]) F
  let Q := (GroupScheme.baseChange b).obj T.P
  let p : Q ⟶ G := (GroupScheme.baseChange b).map T.p ≫ T.ambient.genericIso.hom
  let l : M ⟶ Q := T.levi.genericIso.inv ≫ (GroupScheme.baseChange b).map T.l
  have hp : IsRelativeParabolicSubgroup p :=
    (T.parabolic.baseChange T.redG b).comp_iso T.ambient.genericIso
  have hl : IsRelativeLeviSubgroup l := levi_iso_comp (T.isLevi.baseChange b)
    T.levi.genericIso.symm T.isConnectedReductive_levi.smooth
  have hlp : l ≫ p = m := by
    dsimp only [l, p]
    rw [Category.assoc, ← Category.assoc ((GroupScheme.baseChange b).map T.l),
      ← Functor.map_comp, T.factor, T.inclusion.generic_comm, Iso.inv_hom_id_assoc]
  let d := (GroupScheme.baseChange b).mapIso T.actP
  have hd : p ≫ T.δ.hom = d.hom ≫ p := by
    change ((GroupScheme.baseChange b).map T.p ≫ T.ambient.genericIso.hom) ≫ T.δ.hom =
      (GroupScheme.baseChange b).map T.actP.hom ≫ (GroupScheme.baseChange b).map T.p ≫ _
    rw [Category.assoc, ← T.act.toHom.generic_comm, ← Category.assoc, ← Functor.map_comp]
    change (GroupScheme.baseChange b).map (T.p ≫ T.act.iso.hom) ≫ _ = _
    rw [T.preservesP, Functor.map_comp, Category.assoc]
  let y := rationalPoints.map l P.x
  have hy : y ≫ p.hom.hom = rationalPoints.map m P.x := by
    change (P.x ≫ l.hom.hom) ≫ p.hom.hom = P.x ≫ m.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hlp]
  let δ := d ≪≫ Q.innerIso y
  have hδ : p ≫ P.adjoint.hom = δ.hom ≫ p := by
    change p ≫ T.δ.hom ≫ (G.innerIso (rationalPoints.map m P.x)).hom =
      (d.hom ≫ (Q.innerIso y).hom) ≫ p
    rw [← Category.assoc p T.δ.hom, hd, Category.assoc d.hom p,
      Category.assoc d.hom (Q.innerIso y).hom, innerIso_hom_comp p y, hy]
  refine ⟨Q, p, l, δ, hp, hl, hlp, hδ, ?_⟩
  have : Mono p.hom.hom := hp.mono
  apply eq_of_comp_eq_of_mono p
  rw [Category.assoc, ← hδ, ← Category.assoc, hlp, hm, Category.assoc, hlp]

/-- The map of neutral fixed groups represents a split-torus centralizer in `D`. -/
private theorem centralizer [CharZero F] (P : CentralizerPoint T i j)
    (hm : m ≫ P.adjoint.hom = P.leviAdjoint.asIso.hom ≫ m)
    {L : GroupScheme (Spec (CommRingCat.of F))} {k : L ⟶ M}
    (hk : IsConnectedFixed P.leviAdjoint k) {f : L ⟶ P.D} (hf : f ≫ P.incl = k ≫ m) :
    ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ P.D),
      IsSplitSubtorus a ∧ (torusCentralizer a).IsRepresentedBy f := by
  have hG := T.isConnectedReductive_ambient
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  obtain ⟨n, hn, -, hpow⟩ := P.finite
  have hunit : IsUnit (n : F) := (Nat.cast_ne_zero.mpr hn.ne').isUnit
  obtain ⟨Q, p, l, δ, hp, hl, hlp, hδ, hβ⟩ := stable_parabolic P hm
  have hD : IsConnectedFixed (Aut.of P.adjoint) P.incl :=
    ⟨inferInstance, P.fixed, P.fix, identityComponentι P.fixed, P.represents, inferInstance, rfl⟩
  exact fixedLeviCentralizer F G hG (Aut.of P.adjoint) n hn hunit (adjoint_pow_eq_one P hpow)
    Q M p l hp hl δ P.leviAdjoint hδ hβ P.D L P.incl k hD hk f (by rw [hlp, hf])

end DiagramCentralizerModels

open DiagramCentralizerModels in
set_option maxHeartbeats 900000 in
/-- The common torus can be chosen in any prescribed intersected Levi model. -/
theorem diagramCentralizerModels : DiagramCentralizerModelsStatement.{u, v, w} := by
  intro F _ _ _ _ _ G M _ X B U m T H _ _ i j P
  obtain ⟨hm, L₀, k₀, f₀, hk₀, hf₀, R, N₀, a, b₀, hR, hN₀, ha, hb₀, -, hlevel, -⟩ :=
    leviIntersection P
  refine ⟨hm, ⟨L₀, k₀, hk₀⟩, ?_⟩
  intro L k hk
  obtain ⟨e, he⟩ := fixed_iso hk₀ hk
  constructor
  · -- Transport the generic identification, keeping the integral Levi subgroup.
    let N : LocalFieldIntegralModel F L :=
      { group := N₀.group, genericIso := N₀.genericIso ≪≫ e }
    let b : N.Hom T.levi k := ⟨b₀.hom, by
      change _ = (N₀.genericIso.hom ≫ e.hom) ≫ k
      rw [Category.assoc, he]
      exact b₀.generic_comm⟩
    exact ⟨N, intersected hN₀ b hb₀⟩
  -- Use the given model from this point on.
  rintro N ⟨hN, ⟨b, hb⟩, -⟩
  let f := e.inv ≫ f₀
  have hf : f ≫ P.incl = k ≫ m := by
    dsimp only [f]
    rw [Category.assoc, hf₀, ← he, Category.assoc e.hom, Iso.inv_hom_id_assoc]
  have hinc : IsClosedSubgroup T.inclusion.hom := by
    rw [← T.factor]
    exact T.isLevi.isClosedSubgroup.comp (relativeParabolicClosed _ _ _ _ T.redG T.parabolic)
  obtain ⟨c, hc⟩ := closed_lift a ha (b.comp T.inclusion) (hb.comp hinc) hf
  obtain ⟨A, aD, haD, hcent⟩ := DiagramCentralizerModels.centralizer P hm hk hf
  obtain ⟨S, t, Z, ht, hZ, ⟨z⟩⟩ := reductiveModelTorus F L N hN
  have hD : IsConnectedReductive P.D :=
    IsConnectedReductive.of_iso R.genericIso.symm (hR.isConnectedReductive_algebraMap F)
  have hL : IsConnectedReductive L :=
    IsConnectedReductive.of_iso N.genericIso.symm (hN.isConnectedReductive_algebraMap F)
  have htD := isMaximallySplitMaximalTorus_comp_centralizer haD hcent hD hL ht
  have : IsCommMonObj Z.group.X := Z.isCommMonObj_group
  have hz := (IntegralModel.Hom.isClosedSubgroup_isFibrewiseMaximalTorus hN ht.1 hZ z).1
  let C : CentralizerModel P :=
    { torus := S
      t := t ≫ f
      maximal := htD
      tM := t ≫ k
      inLevi := by rw [Category.assoc t f, hf, Category.assoc t k]
      model := R
      reductive := hR
      level := hlevel.symm
      torusModel := Z
      torusReductive := hZ
      torusIntegral := z.comp c }
  exact ⟨C, f, t, hf, rfl, rfl, ⟨A, aD, haD, hcent⟩, ht, intersected hR a ha,
    intersected hN c hc, intersected hZ z hz, intersected hZ (z.comp c) (hz.comp hc)⟩

end Langlands.Endoscopy.Weighted

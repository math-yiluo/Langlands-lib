import Langlands.Endoscopy.Weighted.DiagramCentralizerFace
import Langlands.Endoscopy.Weighted.TwistedSplitComponent
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Derived.CenterReduction
import Langlands.GroupScheme.Rational.TorusNormalizer

/-! # A defining cocharacter on the torus of the twisted centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme FixedLeviCentralizerProof

universe u v w

namespace DiagramCentralizerFace

section Field

variable {F : Type u} [Field F] {G M Q D : GroupScheme (Spec (CommRingCat.of F))}

open CommGroupScheme in
/-- Sum the orbit in a common maximal split torus, retaining both the dynamic
parabolic and its specified Levi. -/
theorem invariant_cocharacter (hG : IsConnectedReductive G) [IsAffineHom M.X.hom]
    {p : Q ⟶ G} {m : M ⟶ G} (hm : IsClosedSubgroup m)
    (α : Aut G) {n : ℕ} (hn : 0 < n) (hα : α ^ n = 1)
    (δ : Q ≅ Q) (β : M ≅ M) (hpδ : p ≫ α.asIso.hom = δ.hom ≫ p)
    (hmβ : m ≫ α.asIso.hom = β.hom ≫ m)
    (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hP : SubgroupFunctor.range p = Dynamic.parabolic ψ)
    (hZ : SubgroupFunctor.range m = Dynamic.centralizer ψ) :
    ∃ ξ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G,
      ξ ≫ α.asIso.hom = ξ ∧ Dynamic.parabolic ξ = SubgroupFunctor.range p ∧
      Dynamic.centralizer ξ = SubgroupFunctor.range m := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : Mono m.hom.hom := hm.mono_overHom
  let orbit (r : ℕ) := ψ ≫ (α ^ r).asIso.hom
  have zero : orbit 0 = ψ := by simp only [orbit, pow_zero, Aut.one_asIso, Iso.refl_hom,
    Category.comp_id]
  have step (r : ℕ) : orbit (r + 1) = orbit r ≫ α.asIso.hom := by
    simp only [orbit, pow_succ', Aut.mul_asIso, Iso.trans_hom, Category.assoc]
  have face (r : ℕ) : Dynamic.parabolic (orbit r) = SubgroupFunctor.range p ∧
      Dynamic.centralizer (orbit r) = SubgroupFunctor.range m := by
    induction r with
    | zero => rw [zero]; exact ⟨hP.symm, hZ.symm⟩
    | succ r ih =>
      rw [step, parabolic_comp_hom, centralizer_comp_hom, ih.1, ih.2]
      exact ⟨comap_inv_range α.asIso δ hpδ, comap_inv_range α.asIso β hmβ⟩
  -- The torus through ψ lies in M, and each translate is central in M.
  obtain ⟨A, a, c₀, ha, hc₀⟩ := cocharacterMaximalSplitTorus F G ψ
  have rep : (Dynamic.centralizer ψ).IsRepresentedBy m := ⟨inferInstance, hZ⟩
  have haM : SubgroupFunctor.range a ≤ Dynamic.centralizer ψ := by
    rw [← hc₀]
    exact range_le_centralizer_groupHom_comp a c₀
  let s := rep.liftOfLE a haM
  have hs : s ≫ m = a := rep.liftOfLE_comp _ _
  have hsmax : IsMaximalSplitTorus (s ≫ m) := hs.symm ▸ ha
  have lift (r : ℕ) : ∃ ν : cocharacterLattice A, groupHom ν ≫ a = orbit r := by
    have hle : SubgroupFunctor.range (orbit r) ≤ Dynamic.centralizer ψ := by
      rw [← hZ, ← (face r).2]
      exact range_le_centralizer _
    have hf := rep.liftOfLE_comp (orbit r) hle
    have hc : IsCentral (rep.liftOfLE (orbit r) hle) := by
      apply isCentral_of_range_le_centralizer m
      rw [hf, (face r).2]
    obtain ⟨ν, hν⟩ := exists_cocharacter_of_isCentral hm hsmax _ hc
    exact ⟨ν, by rw [← hs, ← Category.assoc, hν, hf]⟩
  choose ν hν using lift
  have hνP (r : ℕ) : Dynamic.parabolic (groupHom (ν r) ≫ a) = SubgroupFunctor.range p := by
    rw [hν, (face r).1]
  refine ⟨groupHom (∑ r ∈ Finset.range n, ν r) ≫ a, ?_, ?_, ?_⟩
  · have shift (r : ℕ) : groupHom (ν r) ≫ a ≫ α.asIso.hom = groupHom (ν (r + 1)) ≫ a := by
      rw [← Category.assoc, hν, hν, step]
    have last : ν n = ν 0 := by
      have : Mono a.hom.hom := ha.1.2.mono_overHom
      change groupHom (ν n) = groupHom (ν 0)
      apply cancel_mono_hom a
      rw [hν, hν, zero]
      simp only [orbit, hα, Aut.one_asIso, Iso.refl_hom, Category.comp_id]
    have cycle : ∑ r ∈ Finset.range n, ν (r+1) = ∑ r ∈ Finset.range n, ν r := by
      apply add_right_cancel (b := ν 0)
      rw [← Finset.sum_range_succ' ν, Finset.sum_range_succ, last]
    rw [Category.assoc, sum_comp_shift a _ ν shift, cycle]
  · exact (SimultaneousTransfer.LeviCentralizerProof.sum_parabolic a hG ha.1.1 ν _
      (fun r => (hνP r).symm) n hn).symm
  · apply le_antisymm
    · refine (centralizer_sum_le hG a ha (Finset.range n) ν (Finset.mem_range.mpr hn)
        (fun b _ => (hνP b).trans (hνP 0).symm)).trans ?_
      rw [hν, (face 0).2]
    · exact le_centralizer_sum a _ _ ν fun r _ => by rw [hν, (face r).2]

private theorem range_le_comap_iff {S : Scheme.{u}} {H K J : GroupScheme S}
    {a : H ⟶ K} {b : K ⟶ J} {Z : SubgroupFunctor J} :
    SubgroupFunctor.range a ≤ Z.comap b ↔ SubgroupFunctor.range (a ≫ b) ≤ Z := by
  rw [SubgroupFunctor.range_le_iff_comap_eq_top, SubgroupFunctor.range_le_iff_comap_eq_top,
    SubgroupFunctor.comap_comp]

/-- If the maximal torus of `D` lands in the ambient centralizer, the
cocharacter of `D` factors through that very torus. -/
private theorem factor_torus (hD : IsConnectedReductive D)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {t : A.toGrp ⟶ D}
    (ht : IsMaximalTorus t) {i : D ⟶ G} [Mono i.hom.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ D)
    (h : SubgroupFunctor.range (t ≫ i) ≤ Dynamic.centralizer (χ ≫ i)) :
    ∃ ν : cocharacterLattice A, CommGroupScheme.groupHom ν ≫ t = χ := by
  have hr : (torusCentralizer t).IsRepresentedBy t :=
    ⟨ht.2.1.mono_overHom, (maximalTorusCentralizer F D hD A t ht).symm⟩
  have hle : SubgroupFunctor.range χ ≤ torusCentralizer t := by
    rw [torusCentralizer_eq_centralizer_range, SubgroupFunctor.le_centralizer_iff,
      ← torusCentralizer_eq_centralizer_range χ, torusCentralizer_gm_eq_dynamicCentralizer,
      Dynamic.centralizer_eq_comap_of_mono χ i, range_le_comap_iff]
    exact h
  exact ⟨Additive.ofMul (hr.liftOfLE χ hle), hr.liftOfLE_comp χ hle⟩

/-- The inverse image of `M` is a connected dynamic centralizer. Hence its
map to `M` factors through any presentation of the neutral fixed group. -/
private theorem represents (hD : IsConnectedReductive D) {i : D ⟶ G} [Mono i.hom.hom]
    {m : M ⟶ G} [Mono m.hom.hom] {α : Aut G} {β : Aut M} (hi : IsConnectedFixed α i)
    (hm : m ≫ α.asIso.hom = β.asIso.hom ≫ m)
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ D}
    (hZ : Dynamic.centralizer χ = (SubgroupFunctor.range m).comap i)
    {L : GroupScheme (Spec (CommRingCat.of F))} {k : L ⟶ M} (hk : IsConnectedFixed β k)
    {f : L ⟶ D} (hf : f ≫ i = k ≫ m) : (Dynamic.centralizer χ).IsRepresentedBy f := by
  have : Mono k.hom.hom := by
    obtain ⟨-, C, c, j, hc, hj, rfl⟩ := hk
    have : Mono j.hom.hom := Over.mono_of_mono_left _
    have : Mono c.hom.hom := hc.1
    rw [Grp.comp_hom_hom]
    infer_instance
  have : Mono (f ≫ i).hom.hom := by rw [hf, Grp.comp_hom_hom]; infer_instance
  rw [Grp.comp_hom_hom] at this
  refine ⟨mono_of_mono _ i.hom.hom, le_antisymm ?_ ?_⟩
  · rw [hZ, range_le_comap_iff, hf]
    exact SubgroupFunctor.range_comp_le _ _
  have : IsAffineHom D.X.hom := hD.isAffineHom
  have : Smooth D.X.hom := hD.smooth
  have : ConnectedSpace D.X.left := hD.connectedSpace
  have : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  let z := Dynamic.Affine.centralizerHom χ
  have hz : (Dynamic.centralizer χ).IsRepresentedBy z :=
    Dynamic.Affine.isRepresentedBy_centralizerHom χ
  have : ConnectedSpace (Dynamic.Affine.centralizerScheme χ).X.left :=
    DynamicBaseConnected.connectedSpace_centralizer D χ hz
  have hle : SubgroupFunctor.range (z ≫ i) ≤ SubgroupFunctor.range m := by
    rw [← range_le_comap_iff, ← hZ, hz.2]
  have hM : (SubgroupFunctor.range m).IsRepresentedBy m := ⟨inferInstance, rfl⟩
  let g := hM.liftOfLE (z ≫ i) hle
  have hg : g ≫ m = z ≫ i := hM.liftOfLE_comp _ _
  have hfix : g ≫ β.asIso.hom = g := by
    apply cancel_mono_hom m
    rw [Category.assoc, ← hm, ← Category.assoc, hg, Category.assoc,
      comp_hom_eq_of_isConnectedFixed hi]
  obtain ⟨u, hu⟩ := exists_lift_of_isConnectedFixed hk g hfix
  have huf : u ≫ f = z := by
    apply cancel_mono_hom i
    rw [Category.assoc, hf, ← Category.assoc, hu, hg]
  rw [← hz.2, ← huf]
  exact SubgroupFunctor.range_comp_le _ _

end Field

attribute [local instance] twistedLeviTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
  {T : TwistedLeviModel B U m} {H : Type w} [Group H] [TopologicalSpace H]
  {i : rationalPoints G →* H} {j : X → H}

/-- The generic parabolic and the original Levi admit a common defining
cocharacter fixed by the adjoint action of the twisted point. -/
private theorem generic_face (P : CentralizerPoint T i j)
    (hm : m ≫ P.adjoint.hom = P.leviAdjoint.asIso.hom ≫ m) :
    let p := (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map T.p ≫ T.ambient.genericIso.hom
    ∃ ξ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G, ξ ≫ P.adjoint.hom = ξ ∧
      Dynamic.parabolic ξ = SubgroupFunctor.range p ∧
      Dynamic.centralizer ξ = SubgroupFunctor.range m := by
  let b := Spec.algebraMap ↥𝒪[F] F
  let Q := (GroupScheme.baseChange b).obj T.P
  let p : Q ⟶ G := (GroupScheme.baseChange b).map T.p ≫ T.ambient.genericIso.hom
  let l := (GroupScheme.baseChange b).map T.l
  have hp : IsRelativeParabolicSubgroup p :=
    (T.parabolic.baseChange T.redG b).comp_iso T.ambient.genericIso
  have hl : IsRelativeLeviSubgroup l := T.isLevi.baseChange b
  have hlp : l ≫ p = T.levi.genericIso.hom ≫ m := by
    dsimp only [l, p]
    rw [← Category.assoc, ← Functor.map_comp, T.factor, T.inclusion.generic_comm]
  have hG := T.isConnectedReductive_ambient
  obtain ⟨ψ, hψP, hψZ⟩ := exists_cocharacter_of_relative hG hp hl
  rw [hlp, SubgroupFunctor.range_iso_comp] at hψZ
  -- On the parabolic the origin action is followed by conjugation by the lift of x.
  let d := (GroupScheme.baseChange b).mapIso T.actP
  have hd : p ≫ T.δ.hom = d.hom ≫ p := by
    change ((GroupScheme.baseChange b).map T.p ≫ T.ambient.genericIso.hom) ≫ T.δ.hom =
      (GroupScheme.baseChange b).map T.actP.hom ≫ (GroupScheme.baseChange b).map T.p ≫ _
    rw [Category.assoc, ← T.act.toHom.generic_comm, ← Category.assoc, ← Functor.map_comp]
    change (GroupScheme.baseChange b).map (T.p ≫ T.act.iso.hom) ≫ _ = _
    rw [T.preservesP, Functor.map_comp, Category.assoc]
  let y := rationalPoints.map (T.levi.genericIso.inv ≫ l) P.x
  have hy : y ≫ p.hom.hom = rationalPoints.map m P.x := by
    change (P.x ≫ (T.levi.genericIso.inv ≫ l).hom.hom) ≫ p.hom.hom = P.x ≫ m.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, Category.assoc, hlp, Iso.inv_hom_id_assoc]
  have hδ : p ≫ P.adjoint.hom = (d ≪≫ Q.innerIso y).hom ≫ p := by
    change p ≫ T.δ.hom ≫ (G.innerIso (rationalPoints.map m P.x)).hom =
      (d.hom ≫ (Q.innerIso y).hom) ≫ p
    rw [← Category.assoc p T.δ.hom, hd, Category.assoc d.hom p,
      Category.assoc d.hom (Q.innerIso y).hom, innerIso_hom_comp p y, hy]
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : IsAffineHom M.X.hom := T.isConnectedReductive_levi.isAffineHom
  obtain ⟨n, hn, -, hpow⟩ := P.finite
  exact invariant_cocharacter hG T.isClosedSubgroup_hom (Aut.of P.adjoint) hn
    (CentralizerModelReduction.adjoint_pow_eq_one P hpow) (d ≪≫ Q.innerIso y)
    P.leviAdjoint.asIso hδ hm ψ hψP hψZ

end DiagramCentralizerFace

open DiagramCentralizerFace in
/-- The torus of each centralizer model supplies one cocharacter defining the
prescribed parabolic and Levi both in the ambient group and by restriction. -/
theorem diagramCentralizerFace : DiagramCentralizerFaceStatement.{u,v,w} := by
  intro F _ _ _ _ G M _ X B U m T H _ _ i j P C p
  have hm : m ≫ P.adjoint.hom = P.leviAdjoint.asIso.hom ≫ m := by
    change m ≫ T.δ.hom ≫ (G.innerIso (rationalPoints.map m P.x)).hom =
      (T.δM.hom ≫ (M.innerIso P.x).hom) ≫ m
    rw [← Category.assoc, T.preserves, Category.assoc, Category.assoc, innerIso_hom_comp]
    rfl
  obtain ⟨ξ, hfix, hP, hZ⟩ := generic_face P hm
  have hi : IsConnectedFixed (Aut.of P.adjoint) P.incl :=
    ⟨inferInstance, P.fixed, P.fix, identityComponentι P.fixed, P.represents, inferInstance, rfl⟩
  have : ConnectedSpace (Gm (Spec (CommRingCat.of F))).toGrp.X.left :=
    isSplitTorus_gm.connectedSpace
  obtain ⟨χ, hχ⟩ := exists_lift_of_isConnectedFixed hi ξ hfix
  have hD : IsConnectedReductive P.D := IsConnectedReductive.of_iso C.model.genericIso.symm
    (C.reductive.isConnectedReductive_algebraMap F)
  have hclosed : IsClosedSubgroup P.incl :=
    (IdentityComponent.isClosedSubgroup_identityComponentι P.fixed).comp
      (P.represents.isClosedSubgroup_of_isClosedRepresentable
        (endomorphismFixedSubgroup_isClosedRepresentable _))
  have : Mono P.incl.hom.hom := hclosed.mono_overHom
  have : Mono m.hom.hom := T.mono_hom
  obtain ⟨ν, hν⟩ := factor_torus hD C.maximal.1 (i := P.incl) χ (by
    rw [C.inLevi, hχ, hZ]
    exact SubgroupFunctor.range_comp_le _ _)
  have hZD : Dynamic.centralizer χ = (SubgroupFunctor.range m).comap P.incl := by
    rw [Dynamic.centralizer_eq_comap_of_mono χ P.incl, hχ, hZ]
  refine ⟨ν, ?_⟩
  dsimp only
  rw [hν]
  refine ⟨by rw [hχ, hP], by rw [hχ, hZ], ?_, hZD, ?_⟩
  · rw [Dynamic.parabolic_eq_comap_of_isClosedSubgroup χ P.incl hclosed, hχ, hP]
  · intro L k hk f hf
    exact represents hD hi hm hZD hk hf

end Langlands.Endoscopy.Weighted

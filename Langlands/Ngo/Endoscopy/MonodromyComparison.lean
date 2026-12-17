import Langlands.Ngo.Endoscopy.MonodromyFiber

/-! # Descent of pointed comparisons -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.FiniteEtale

universe u v w

namespace Langlands.Ngo.EtaleRightTorsor.Monodromy

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {D E : Type v} [Group D] [Group E] {T S R U : Over X}

/-- On every test scheme we may work locally with lifts to the chosen charts. -/
theorem covered {ι : Type u} (V : ι → Over X) [∀ i, Etale (V i).hom]
    (hv : ∀ x : X, ∃ i y, (V i).hom y = x) (T : Over X) :
    Sieve.ofArrows (fun i => pairObj T (V i)) (fun i => fst T (V i)) ∈
      (Scheme.etaleTopology.over X) T := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  have hc (y : T.left) : ∃ i, ∃ z : ↥(Limits.pullback T.hom (V i).hom),
      pullback.fst T.hom (V i).hom z = y := by
    obtain ⟨i, x, hx⟩ := hv (T.hom y)
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback y x hx.symm
    exact ⟨i, z, hz⟩
  exact (Scheme.Cover.mkOfCovers ι (fun i => Limits.pullback T.hom (V i).hom)
    (fun i => pullback.fst T.hom (V i).hom) hc (fun i => inferInstance) :
      Scheme.Cover (Scheme.precoverage @Etale) T.left).mem_grothendieckTopology

def liftSieve (T U : Over X) : Sieve T where
  arrows := fun S _ => Nonempty (S ⟶ U)
  downward_closed := fun {_ _ _} ⟨a⟩ g => ⟨g ≫ a⟩

theorem liftSieve_mem [Etale U.hom] (hU : Function.Surjective U.hom) (T : Over X) :
    liftSieve T U ∈ (Scheme.etaleTopology.over X) T := by
  apply (Scheme.etaleTopology.over X).superset_covering _
    (covered (fun _ : PUnit.{u+1} => U) (fun x => ⟨⟨⟩, hU x⟩) T)
  intro S a ha
  obtain ⟨i, f, -⟩ := Sieve.ofArrows.exists ha
  exact ⟨f ≫ snd T U⟩

variable {F : (Over X)ᵒᵖ ⥤ Type w}

theorem local_ext [Etale U.hom] (hU : Function.Surjective U.hom)
    (hF : Presheaf.IsSheaf (Scheme.etaleTopology.over X) F) {a b : F.obj (op T)}
    (h : ∀ {S : Over X} (f : S ⟶ T) (_ : S ⟶ U), F.map f.op a = F.map f.op b) : a = b := by
  apply (((isSheaf_iff_isSheaf_of_type _ _).mp hF) _ (liftSieve_mem hU T)).isSeparatedFor.ext
  exact fun _ f hf => h f (Classical.choice hf)

theorem descend [Etale U.hom] (hU : Function.Surjective U.hom)
    (hF : Presheaf.IsSheaf (Scheme.etaleTopology.over X) F)
    (b : ∀ {S : Over X}, (S ⟶ T) → (S ⟶ U) → F.obj (op S))
    (h : ∀ {S R : Over X} (f : S ⟶ T) (g : S ⟶ U) (i : R ⟶ S) (j : R ⟶ U),
      F.map i.op (b f g) = b (i ≫ f) j) :
    ∃ a : F.obj (op T), ∀ {S : Over X} (f : S ⟶ T) (g : S ⟶ U), F.map f.op a = b f g := by
  let c : (liftSieve T U).arrows.FamilyOfElements F := fun _ f hf => b f (Classical.choice hf)
  have hc : c.Compatible := by
    intro A B C i j f g hf hg e
    let a : A ⟶ U := Classical.choice hf
    let d : B ⟶ U := Classical.choice hg
    exact (h f a i (i ≫ a)).trans (by rw [e]; exact (h g d j (i ≫ a)).symm)
  obtain ⟨a, ha, -⟩ := ((isSheaf_iff_isSheaf_of_type _ _).mp hF) _ (liftSieve_mem hU T) c hc
  refine ⟨a, fun {S} f g => (ha f ⟨g⟩).trans ?_⟩
  simpa using h f (Classical.choice (show Nonempty (S ⟶ U) from ⟨g⟩)) (𝟙 S) g

variable {P : EtaleRightTorsor X D} {Q : EtaleRightTorsor X E} (φ : D →* E)
  (a : P.F.obj (op U)) (b : Q.F.obj (op U))

def imageAt (p : P.F.obj (op T)) (i : S ⟶ T) (g : S ⟶ U) :=
  Q.act (Q.F.map g.op b) (LocallyConstant.map φ (coord P (P.F.map g.op a) (P.F.map i.op p)))

variable (h : ∀ {S : Over X} (f g : S ⟶ U),
    LocallyConstant.map φ (coord P (P.F.map f.op a) (P.F.map g.op a)) =
      coord Q (Q.F.map f.op b) (Q.F.map g.op b))

include h in
theorem imageAt_compat (p : P.F.obj (op T)) (i : S ⟶ T) (g : S ⟶ U) (j : R ⟶ S) (k : R ⟶ U) :
    Q.F.map j.op (imageAt φ a b p i g) = imageAt φ a b p (j ≫ i) k := by
  unfold imageAt
  rw [Q.restrict_act, res_comp]
  change Q.act _ (LocallyConstant.map φ ((coord P _ _).comap j.left.base.hom)) = _
  rw [← coord_map, res_comp, res_comp]
  rw [← act_coord Q (Q.F.map k.op b) (Q.F.map (j ≫ g).op b), Q.act_mul, ← h,
    ← coord_mul P (P.F.map k.op a) (P.F.map (j ≫ g).op a) (P.F.map (j ≫ i).op p)]
  apply congrArg (Q.act _)
  ext
  exact (map_mul φ _ _).symm

include h in
theorem glueComparison [Etale U.hom] (hU : Function.Surjective U.hom) :
    ∃! c : ChangeOfGroup P Q φ, c.map.app (op U) a = b := by
  have ex (T : Over X) (p : P.F.obj (op T)) :=
    descend hU Q.sheaf (T := T) (imageAt φ a b p) (imageAt_compat φ a b h p)
  choose m hm using ex
  have nat {S T : Over X} (f : S ⟶ T) (p : P.F.obj (op T)) :
      m S (P.F.map f.op p) = Q.F.map f.op (m T p) := by
    apply local_ext hU Q.sheaf
    intro R i g
    rw [hm _ _ i g, res_comp, hm _ _ (i ≫ f) g]
    unfold imageAt
    rw [res_comp]
  let c : ChangeOfGroup P Q φ := {
    map := { app := fun T => ↾(m T.unop)
             naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ (nat f.unop) }
    map_act := by
      intro T p d
      change m T _ = Q.act (m T p) _
      apply local_ext hU Q.sheaf
      intro S i g
      rw [hm _ _ i g, Q.restrict_act, hm _ _ i g]
      unfold imageAt
      rw [P.restrict_act, Q.act_mul, ← coord_mul P _ (P.F.map i.op p),
        coord_eq P _ _ rfl]
      apply congrArg (Q.act _)
      ext
      exact map_mul φ _ _ }
  have hc : c.map.app (op U) a = b := by
    have e := hm U a (𝟙 U) (𝟙 U)
    simp only [imageAt, op_id] at e
    rw [coord_eq P _ _ (P.act_one _)] at e
    have h1 : LocallyConstant.map φ (1 : LocallyConstant U.left D) = 1 := by ext; exact map_one φ
    rw [h1, Q.act_one] at e
    change m U a = b
    simpa using e
  refine ⟨c, hc, fun d hd => ?_⟩
  apply ChangeOfGroup.ext
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro p
  change d.map.app _ p = m T.unop p
  apply local_ext hU Q.sheaf
  intro S i g
  rw [hm _ _ i g, ← NatTrans.naturality_apply]
  unfold imageAt
  rw [← hd, ← NatTrans.naturality_apply, ← d.map_act, act_coord]

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {x : Spec (.of Ω) ⟶ X}
  [ConnectedSpace X] [IsLocallyNoetherian X]

theorem comparison_on_cover (Y : Cover X) [ConnectedSpace Y.obj.left] (y : Fiber x Y)
    (a : P.F.obj (op Y.obj)) (b : Q.F.obj (op Y.obj))
    (h : ∀ γ : endoscopicPiOne x, ∃ d : D,
      P.F.map (transport γ Y y).op a = P.act (P.F.map y.op a) (LocallyConstant.const _ d) ∧
      Q.F.map (transport γ Y y).op b = Q.act (Q.F.map y.op b) (LocallyConstant.const _ (φ d))) :
    ∃! c : ChangeOfGroup P Q φ, c.map.app (op (Over.mk x)) (P.F.map y.op a) = Q.F.map y.op b := by
  have values (w : Fiber x Y) : ∃ d : D,
      P.F.map w.op a = P.act (P.F.map y.op a) (LocallyConstant.const _ d) ∧
      Q.F.map w.op b = Q.act (Q.F.map y.op b) (LocallyConstant.const _ (φ d)) := by
    obtain ⟨γ, hγ⟩ := exists_smul_eq_of_connectedSpace x (geometricFiberFinite x) Y y w
    exact hγ ▸ (h γ)
  have coordinates (w z : Fiber x Y) :
      LocallyConstant.map φ (coord P (P.F.map w.op a) (P.F.map z.op a)) =
        coord Q (Q.F.map w.op b) (Q.F.map z.op b) := by
    obtain ⟨d, hd, hd'⟩ := values w
    obtain ⟨e, he, he'⟩ := values z
    have eq : coord P (P.F.map w.op a) (P.F.map z.op a) = LocallyConstant.const _ (d⁻¹ * e) := by
      apply coord_eq
      rw [hd, he, P.act_mul]
      apply congrArg (P.act _)
      ext
      exact mul_inv_cancel_left d e
    rw [eq]
    symm
    apply coord_eq
    rw [hd', he', Q.act_mul]
    apply congrArg (Q.act _)
    ext
    change φ d * φ (d⁻¹ * e) = φ e
    rw [← map_mul, mul_inv_cancel_left]
  let u := fst Y.obj Y.obj
  let v := snd Y.obj Y.obj
  have hc : LocallyConstant.map φ (coord P (P.F.map u.op a) (P.F.map v.op a)) =
      coord Q (Q.F.map u.op b) (Q.F.map v.op b) := by
    apply lc_ext x (both Y Y)
    intro z
    have eq := coordinates (z ≫ u) (z ≫ v)
    rw [← res_comp, ← res_comp, ← res_comp, ← res_comp, coord_map, coord_map] at eq
    exact DFunLike.congr_fun eq (IsLocalRing.closedPoint Ω)
  have compat {S : Over X} (f g : S ⟶ Y.obj) :
      LocallyConstant.map φ (coord P (P.F.map f.op a) (P.F.map g.op a)) =
        coord Q (Q.F.map f.op b) (Q.F.map g.op b) := by
    have eq := congrArg (LocallyConstant.comap (pair f g).left.base.hom) hc
    change LocallyConstant.map φ ((coord P _ _).comap (pair f g).left.base.hom) = _ at eq
    rw [← coord_map, ← coord_map, res_comp, res_comp, res_comp, res_comp,
      pair_fst, pair_snd] at eq
    exact eq
  obtain ⟨c, hca, hu⟩ := glueComparison φ a b compat (surj y)
  refine ⟨c, by dsimp only; rw [NatTrans.naturality_apply, hca], fun d hd => hu d ?_⟩
  dsimp only at hd ⊢
  rw [NatTrans.naturality_apply] at hd
  have eq := coord_at Q (d.map.app _ a) b y
  rw [hd, coord_eq Q _ _ (Q.act_one _)] at eq
  have h1 : coord Q (d.map.app _ a) b = 1 := by
    rw [LocallyConstant.eq_const (coord Q (d.map.app _ a) b) (pt y)]
    ext
    exact (DFunLike.congr_fun eq (IsLocalRing.closedPoint Ω)).symm
  have he := act_coord Q (d.map.app _ a) b
  rw [h1, Q.act_one] at he
  exact he

theorem comparison (p : P.Frame x) (ρ : endoscopicPiOne x →* D) (hp : P.HasMonodromy x p ρ)
    (q : Q.Frame x) (hq : Q.HasMonodromy x q (φ.comp ρ)) :
    ∃! c : ChangeOfGroup P Q φ, c.map.app (op (Over.mk x)) p = q := by
  obtain ⟨_, Y, y, a, ha, hr⟩ := hp
  obtain ⟨_, Z, z, b, hb, hs⟩ := hq
  obtain ⟨C, hC, i, c, hi⟩ := connectedRefinement (Y := both Y Z) (pair y z)
  let f := i ≫ fst Y.obj Z.obj
  let g := i ≫ snd Y.obj Z.obj
  have hf : c ≫ f = y := by unfold f; rw [← Category.assoc, hi, pair_fst]
  have hg : c ≫ g = z := by unfold g; rw [← Category.assoc, hi, pair_snd]
  have hp' : P.F.map c.op (P.F.map f.op a) = p := by rw [res_comp, hf, ha]
  have hq' : Q.F.map c.op (Q.F.map g.op b) = q := by rw [res_comp, hg, hb]
  rw [← hp', ← hq']
  apply comparison_on_cover φ C c
  intro γ
  refine ⟨ρ γ, ?_, ?_⟩
  · rw [hp', res_comp, ← move, hf, hr]
  · rw [hq', res_comp, ← move, hg, hs]; rfl

end Langlands.Ngo.EtaleRightTorsor.Monodromy

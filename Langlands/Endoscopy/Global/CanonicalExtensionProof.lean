import Langlands.Endoscopy.Global.KernelCharacter
import Langlands.Group.MatrixGroupCharacter
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters
import Langlands.Endoscopy.Data.OutProof
import Langlands.GroupScheme.Torus.MaximalSelfCentralizingDescent
import Langlands.GroupScheme.Torus.RelativeHenselianSplitting

/-! # Existence of the canonical extension of the kernel character

This module proves `Realization.Auxiliary.Central.CanonicalExtensionStatement`: for an auxiliary
datum, a central induced torus `Z` of `G` with inverse image `Z̃'` in `H̃'`, and compatible
projections from the `L`-group of `H̃'` onto the duals of `Z̃'` and `Z`, the restriction of the
projection onto `Ẑ̃'` to `𝒢'` is, up to the projection onto `Ẑ`, a dual cocycle on `W_F`; the
associated automorphic character of `Z̃'` is the canonical extension, and it restricts to the
kernel character on `C̃'` (Arthur, *A stable trace formula I*, p. 58). -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor (dualAct cocharacterMap)
open Multiplicative

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

namespace CanonicalExtension

section Field

variable {F : Type} [Field F]

/-- The identity of `W` acts trivially on the dual torus. -/
theorem dualAct_one_left {W : Type} [Group W] (q : W →* Field.absoluteGaloisGroup F)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : DualTorus F T) :
    dualAct q (dualGalois F T) 1 t = t := by
  ext y
  simp [dualAct]

/-- The action of `W` on dual tori commutes with pulling back along a homomorphism of tori. -/
theorem dualAct_comp {W : Type} [Group W] (q : W →* Field.absoluteGaloisGroup F)
    {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ T') (w : W)
    (t : DualTorus F T') :
    dualAct q (dualGalois F T) w
        (t.comp (cocharacterMap F (AlgebraicClosure F) f).toMultiplicative) =
      (dualAct q (dualGalois F T') w t).comp
        (cocharacterMap F (AlgebraicClosure F) f).toMultiplicative := by
  refine MonoidHom.ext fun y => ?_
  change t (ofAdd (cocharacterMap F (AlgebraicClosure F) f
      ((dualGalois F T) (q w)⁻¹ (toAdd y)))) =
    t (ofAdd ((dualGalois F T') (q w)⁻¹ (cocharacterMap F (AlgebraicClosure F) f (toAdd y))))
  congr 2
  exact (cocharacterLattice.galoisRepresentation_postcompose F (AlgebraicClosure F) f _ _).symm

/-- Every element of `W` fixes the trivial point of the dual torus. -/
theorem dualAct_one_right {W : Type} [Group W] (q : W →* Field.absoluteGaloisGroup F)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (w : W) :
    dualAct q (dualGalois F T) w 1 = 1 :=
  MonoidHom.one_comp _

/-- Each element of `W` acts on the dual torus by a group homomorphism. -/
theorem dualAct_mul {W : Type} [Group W] (q : W →* Field.absoluteGaloisGroup F)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (w : W) (t u : DualTorus F T) :
    dualAct q (dualGalois F T) w (t * u) =
      dualAct q (dualGalois F T) w t * dualAct q (dualGalois F T) w u :=
  MonoidHom.ext fun _ => rfl

/-- Each element of `W` acts on the dual torus compatibly with inverses. -/
theorem dualAct_inv {W : Type} [Group W] (q : W →* Field.absoluteGaloisGroup F)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (w : W) (t : DualTorus F T) :
    dualAct q (dualGalois F T) w t⁻¹ = (dualAct q (dualGalois F T) w t)⁻¹ :=
  MonoidHom.ext fun _ => rfl

end Field

section Number

variable {F : Type} [Field F] [NumberField F]

/-- On a central extension, the kernel torus is killed by the projection. -/
theorem kernel_comp_map_eq_one {H G : GlobalKGroup F} (E : GlobalCentralExtension H G)
    (i : H.Index) :
    (E.globalKernel.embed i).hom.hom ≫ (E.map i).hom.hom = 1 := by
  have hq := (E.quotient i).2.2.2
  rw [← E.kernel_eq] at hq
  have hx : (E.globalKernel.embed i).hom.hom ∈
      (SubgroupFunctor.range (kernelι (E.map i))).carrier _ := by
    rw [hq]
    exact SubgroupFunctor.mem_range.2 ⟨𝟙 _, Category.id_comp _⟩
  exact (mem_range_kernelι_iff _ _).1 hx

variable {S : Setting F} {D : S.Datum} {R : Realization D} {A : R.Auxiliary}
  {Z : GlobalCentralTorus S.G}

/-- The composite `C̃' → Z̃' → Z` is trivial. -/
theorem inject_comp_project (C : A.Central Z) : C.inject ≫ C.project = 0 := by
  have : IsClosedImmersion C.embed.hom.hom.left := C.closed
  have hmono : Mono C.embed.hom.hom := Over.mono_of_mono_left _
  have hk := kernel_comp_map_eq_one A.extension A.index
  have hw : (C.torus.embed A.index).hom.hom ≫ (A.projection A.index).hom.hom =
      (CommGroupScheme.groupHom C.project).hom.hom ≫ C.embed.hom.hom :=
    congrArg (fun g => g.hom.hom) (C.preimage A.index).w
  have hie : (CommGroupScheme.groupHom C.inject).hom.hom ≫ (C.torus.embed A.index).hom.hom =
      (A.extension.globalKernel.embed A.index).hom.hom :=
    congrArg (fun g => g.hom.hom) (C.inject_embed A.index)
  refine CommGroupScheme.hom_ext_points fun U x => ?_
  rw [← cancel_mono C.embed.hom.hom]
  change (x ≫ ((CommGroupScheme.groupHom C.inject).hom.hom ≫
      (CommGroupScheme.groupHom C.project).hom.hom)) ≫ C.embed.hom.hom =
    (x ≫ (1 : _ ⟶ _)) ≫ C.embed.hom.hom
  rw [MonObj.comp_one, MonObj.one_comp]
  simp only [Category.assoc]
  rw [← hw, ← Category.assoc (CommGroupScheme.groupHom C.inject).hom.hom, hie]
  change x ≫ (A.extension.globalKernel.embed A.index).hom.hom ≫
    ((A.extension.map A.index).hom.hom ≫
      (A.baseIso (A.extension.index A.index)).hom.hom.hom) = 1
  rw [← Category.assoc _ (A.extension.map A.index).hom.hom, hk, MonObj.one_comp,
    MonObj.comp_one]

/-- A character of `Ẑ` pulled back to `Ĉ'` through `Z̃'` is trivial. -/
theorem comp_project_comp_inject (C : A.Central Z) (t : DualTorus F Z.Z) :
    (t.comp (cocharacterMap F (AlgebraicClosure F) C.project).toMultiplicative).comp
      (cocharacterMap F (AlgebraicClosure F) C.inject).toMultiplicative = 1 := by
  refine MonoidHom.ext fun y => ?_
  change t (ofAdd (cocharacterMap F (AlgebraicClosure F) C.project
    (cocharacterMap F (AlgebraicClosure F) C.inject (toAdd y)))) = 1
  have h : cocharacterMap F (AlgebraicClosure F) C.project
      (cocharacterMap F (AlgebraicClosure F) C.inject (toAdd y)) = 0 := by
    change (toAdd y ≫ (CommGroupScheme.baseChange
      (algebraBaseMap F (AlgebraicClosure F))).map C.inject) ≫
        (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map C.project = 0
    rw [Category.assoc, ← Functor.map_comp, inject_comp_project C, Functor.map_zero,
      Limits.comp_zero]
  rw [h, ofAdd_zero, map_one]

/-- The factorizations of `Z̃'` and `Z` through maximal tori `T_H ⊂ H` and `T ⊂ G` are compatible
with the projection: if `f : T_H → T` covers `H → G`, then `Z̃' → T_H → T` equals `Z̃' → Z → T`. -/
theorem torus_factor_comp (C : A.Central Z) {a : Choice F (A.H.component A.index).G}
    {b : Choice F R.group.G} (fab : a.torus ⟶ b.torus)
    (hfab : CommGroupScheme.groupHom fab ≫ b.inclusion = a.inclusion ≫ A.projection A.index)
    (kt : C.torus.Z ⟶ a.torus)
    (hkt : CommGroupScheme.groupHom kt ≫ a.inclusion = C.torus.embed A.index)
    (k : Z.Z ⟶ b.torus) (hk : CommGroupScheme.groupHom k ≫ b.inclusion = C.embed)
    (hbmono : Mono b.inclusion.hom.hom) : kt ≫ fab = C.project ≫ k := by
  refine CommGroupScheme.hom_ext_points fun U x => ?_
  rw [← cancel_mono b.inclusion.hom.hom]
  have e1 : (CommGroupScheme.groupHom fab).hom.hom ≫ b.inclusion.hom.hom =
      a.inclusion.hom.hom ≫ (A.projection A.index).hom.hom :=
    congrArg (fun g => g.hom.hom) hfab
  have e2 : (CommGroupScheme.groupHom kt).hom.hom ≫ a.inclusion.hom.hom =
      (C.torus.embed A.index).hom.hom := congrArg (fun g => g.hom.hom) hkt
  have e3 : (C.torus.embed A.index).hom.hom ≫ (A.projection A.index).hom.hom =
      (CommGroupScheme.groupHom C.project).hom.hom ≫ C.embed.hom.hom :=
    congrArg (fun g => g.hom.hom) (C.preimage A.index).w
  have e4 : (CommGroupScheme.groupHom k).hom.hom ≫ b.inclusion.hom.hom = C.embed.hom.hom :=
    congrArg (fun g => g.hom.hom) hk
  change (x ≫ ((CommGroupScheme.groupHom kt).hom.hom ≫ (CommGroupScheme.groupHom fab).hom.hom))
      ≫ b.inclusion.hom.hom =
    (x ≫ ((CommGroupScheme.groupHom C.project).hom.hom ≫ (CommGroupScheme.groupHom k).hom.hom))
      ≫ b.inclusion.hom.hom
  simp only [Category.assoc]
  rw [e1, e4, ← Category.assoc (CommGroupScheme.groupHom kt).hom.hom, e2, e3]

end Number

end CanonicalExtension

variable {F : Type} [Field F] [NumberField F]

-- The proof unfolds the large structures of an auxiliary datum and its dual parameters; their
-- elaboration exceeds the default heartbeat budget.
set_option maxHeartbeats 1000000 in
open CanonicalExtension in
/-- **The canonical extension of `λ̃'` exists and restricts to `λ̃'`** (Arthur, *A stable trace
formula I*, p. 58). -/
theorem Realization.Auxiliary.Central.canonicalExtensionStatement :
    Realization.Auxiliary.Central.CanonicalExtensionStatement (F := F) := by
  intro S D R A Z C e _ pair hpair P PZt PZ hKC hDC
  classical
  -- the map `f = (PZt ∘ ξ̃') · (PZ ∘ X_*(p))⁻¹` on `𝒢'`
  obtain ⟨f, hfdef⟩ : ∃ f : D.datum.group → DualTorus F C.torus.Z, ∀ x, f x =
      PZt.map (A.embeddingPoint x) *
        ((PZ.map ⟨x.1, D.datum.le x.2⟩).comp
          (cocharacterMap F (AlgebraicClosure F) C.project).toMultiplicative)⁻¹ :=
    ⟨_, fun _ => rfl⟩
  have hf : ∀ x y, f (x * y) = f x * dualAct S.projection.toMonoidHom
      (dualGalois F C.torus.Z) (x : ComplexGL S.L.untwisted.n × S.W).2 (f y) := by
    intro x y
    have h1 : PZt.map (A.embeddingPoint (x * y)) = PZt.map (A.embeddingPoint x) *
        dualAct S.projection.toMonoidHom (dualGalois F C.torus.Z)
          (x : ComplexGL S.L.untwisted.n × S.W).2 (PZt.map (A.embeddingPoint y)) := by
      rw [A.embeddingPoint_mul, PZt.cocycle, A.embeddingPoint_snd]
    have h2 : PZ.map ⟨(x * y).1, D.datum.le (x * y).2⟩ = PZ.map ⟨x.1, D.datum.le x.2⟩ *
        dualAct S.projection.toMonoidHom (dualGalois F Z.Z)
          (x : ComplexGL S.L.untwisted.n × S.W).2 (PZ.map ⟨y.1, D.datum.le y.2⟩) :=
      PZ.cocycle ⟨x.1, D.datum.le x.2⟩ ⟨y.1, D.datum.le y.2⟩
    rw [hfdef, hfdef, hfdef, h1, h2, MonoidHom.mul_comp, dualAct_mul, dualAct_inv, dualAct_comp]
    refine MonoidHom.ext fun m => ?_
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  have hcont : ∀ y, Continuous fun x : D.datum.group => (f x (ofAdd y) : ℂ) := by
    intro y
    have e : (fun x : D.datum.group => (f x (ofAdd y) : ℂ)) = fun x =>
        (PZt.map (A.embeddingPoint x) (ofAdd y) : ℂ) *
          ((PZ.map ⟨x.1, D.datum.le x.2⟩
            (ofAdd (cocharacterMap F (AlgebraicClosure F) C.project y)) : ℂ))⁻¹ := by
      funext x
      rw [hfdef]
      simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val]
      rfl
    rw [e]
    exact ((PZt.continuous y).comp (A.continuous.subtype_mk _ : Continuous A.embeddingPoint)).mul
      (Continuous.inv₀ ((PZ.continuous _).comp
        (continuous_subtype_val.subtype_mk fun x : D.datum.group => D.datum.le x.2))
        fun x => Units.ne_zero _)
  -- the elements of `Ĝ'` as elements of `𝒢'`
  have hmemD : ∀ g ∈ R.galoisL.dual,
      ((g, (1 : S.W)) : ComplexGL S.L.untwisted.n × S.W) ∈ D.datum.group := by
    intro g hg
    have h : g ∈ D.datum.dual := R.dual_eq ▸ hg
    exact h
  let incl : R.galoisL.dual → D.datum.group := fun g => ⟨(g.1, 1), hmemD g.1 g.2⟩
  have hinclmul : ∀ g h, incl (g * h) = incl g * incl h := fun g h =>
    Subtype.ext (Prod.ext rfl (mul_one 1).symm)
  have hfincl : ∀ g h, f (incl (g * h)) = f (incl g) * f (incl h) := by
    intro g h
    rw [hinclmul, hf]
    exact congrArg (f (incl g) * ·) (dualAct_one_left _ _ _)
  let φ : DualLattice F C.torus.Z → (R.galoisL.dual →* ℂˣ) := fun y =>
    MonoidHom.mk' (fun g => f (incl g) (ofAdd y)) fun g h => by
      simp only [hfincl, MonoidHom.mul_apply]
  have hφc : ∀ y, Continuous fun g => (φ y g : ℂ) := fun y =>
    (hcont y).comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
  -- maximal tori and central factorizations
  obtain ⟨i, a, b, fab, hfab, hemb⟩ := A.dual
  have hi : i = A.index := @Subsingleton.elim _ A.subsingleton_index _ _
  subst hi
  have hGred := R.group.reductive
  have := hGred.smooth
  have := hGred.isAffineHom
  obtain ⟨k0, hk0⟩ : ∃ k0 : Z.Z.toGrp ⟶ b.torus.toGrp, k0 ≫ b.inclusion = C.embed :=
    ⟨_, relativeMaximalTorusCentralFactor_comp hGred.isReductive b.isMaximal.1.relativeTorus
      b.inclusion b.isMaximal.2.1 b.isMaximal.isFibrewiseMaximalTorus C.embed C.central⟩
  obtain ⟨k, hk⟩ : ∃ k : Z.Z ⟶ b.torus, CommGroupScheme.groupHom k ≫ b.inclusion = C.embed :=
    ⟨Additive.ofMul k0, hk0⟩
  have hHred := (A.H.component A.index).reductive
  have := hHred.smooth
  have := hHred.isAffineHom
  obtain ⟨kt0, hkt0⟩ : ∃ kt0 : C.torus.Z.toGrp ⟶ a.torus.toGrp,
      kt0 ≫ a.inclusion = C.torus.embed A.index :=
    ⟨_, relativeMaximalTorusCentralFactor_comp hHred.isReductive a.isMaximal.1.relativeTorus
      a.inclusion a.isMaximal.2.1 a.isMaximal.isFibrewiseMaximalTorus (C.torus.embed A.index)
      (C.torus.central A.index)⟩
  obtain ⟨kt, hkt⟩ : ∃ kt : C.torus.Z ⟶ a.torus,
      CommGroupScheme.groupHom kt ≫ a.inclusion = C.torus.embed A.index :=
    ⟨Additive.ofMul kt0, hkt0⟩
  have hbmono : Mono b.inclusion.hom.hom := by
    have : IsClosedImmersion b.inclusion.hom.hom.left := b.isMaximal.2.1
    exact Over.mono_of_mono_left _
  have hkf : kt ≫ fab = C.project ≫ k := torus_factor_comp C fab hfab kt hkt k hk hbmono
  -- `f` is trivial on the dual torus of `b`
  have htorus : ∀ (z : TorusDualPoints b)
      (hz : (R.dualModel.embed b z, (1 : S.W)) ∈ D.datum.group), f ⟨_, hz⟩ = 1 := by
    intro z hz
    have hval : A.embedding ⟨_, hz⟩ = ((A.dualModel A.index).embed a
        (dualPullback a b ((CommGroupScheme.baseChange
          (algebraBaseMap F (AlgebraicClosure F))).map fab) z), (1 : S.W)) :=
      Prod.ext (hemb z hz) (A.lies_over _)
    have hz' : ((A.dualModel A.index).embed a
        (dualPullback a b ((CommGroupScheme.baseChange
          (algebraBaseMap F (AlgebraicClosure F))).map fab) z), (1 : S.W)) ∈
        (A.galoisL.weilPullback S.projection.toMonoidHom).group :=
      hval ▸ (A.embeddingPoint ⟨_, hz⟩).2
    have heP : A.embeddingPoint ⟨_, hz⟩ = ⟨_, hz'⟩ := Subtype.ext hval
    rw [hfdef, heP, PZt.torus a kt hkt _ hz', hDC b k hk z hz]
    refine mul_inv_eq_one.mpr (MonoidHom.ext fun y => ?_)
    change z (ofAdd ((toAdd y ≫ (CommGroupScheme.baseChange
        (algebraBaseMap F (AlgebraicClosure F))).map kt) ≫ (CommGroupScheme.baseChange
          (algebraBaseMap F (AlgebraicClosure F))).map fab)) =
      z (ofAdd ((toAdd y ≫ (CommGroupScheme.baseChange
        (algebraBaseMap F (AlgebraicClosure F))).map C.project) ≫ (CommGroupScheme.baseChange
          (algebraBaseMap F (AlgebraicClosure F))).map k))
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hkf]
  -- `f` is trivial on `Ĝ'`
  obtain ⟨p, wt, hpw⟩ := (R.dualModel.isDual b).2.2.1
  have hself := (R.dualModel.isDual b).2.2.2.1
  have hTH : Set.range (R.dualModel.embed b) ⊆ (R.galoisL.dual : Set (ComplexGL S.L.n)) := by
    rintro _ ⟨z, rfl⟩
    exact (R.dualModel.isDual b).2.1 ⟨z, rfl⟩
  have hφ1 : ∀ y, φ y = 1 := by
    intro y
    refine Langlands.Group.MatrixGroupCharacter.eq_one_of_trivial_on_centralizer R.galoisL.dual
      (isPolynomiallyDefined_dual R.dualModel.algebraic) R.connected
      (Set.range (R.dualModel.embed b)) hTH p ?_ (φ y) (hφc y) ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨_, hpw z⟩
    · intro g hg hcomm
      have hgr : g ∈ (R.dualModel.embed b).range := by
        rw [← hself]
        exact Subgroup.mem_inf.mpr
          ⟨hg, Subgroup.mem_centralizer_iff.mpr fun t ht => (hcomm t ht).eq.symm⟩
      obtain ⟨z, rfl⟩ := hgr
      exact congrArg (fun t : DualTorus F C.torus.Z => t (ofAdd y)) (htorus z (hmemD _ hg))
  have hfib : ∀ x : D.datum.group, (x : ComplexGL S.L.untwisted.n × S.W).2 = 1 → f x = 1 := by
    intro x hx
    have hg : (x : ComplexGL S.L.untwisted.n × S.W).1 ∈ R.galoisL.dual := by
      have h : (x : ComplexGL S.L.untwisted.n × S.W).1 ∈ D.datum.dual := by
        show ((x : ComplexGL S.L.untwisted.n × S.W).1, (1 : S.W)) ∈ D.datum.group
        rw [← hx]
        exact x.2
      exact R.dual_eq ▸ h
    have hxincl : x = incl ⟨_, hg⟩ := Subtype.ext (Prod.ext rfl hx)
    rw [hxincl]
    refine MonoidHom.ext fun y => ?_
    exact congrArg (fun φ' : R.galoisL.dual →* ℂˣ => φ' ⟨_, hg⟩) (hφ1 (toAdd y))
  -- the parameter `c`
  obtain ⟨s, -, hs⟩ := D.datum.split
  let c : S.W → DualTorus F C.torus.Z := fun w => f ⟨s w, (hs w).1⟩
  have hfc : ∀ x : D.datum.group, f x = c (x : ComplexGL S.L.untwisted.n × S.W).2 := by
    intro x
    let u : D.datum.group := ⟨s (x : ComplexGL S.L.untwisted.n × S.W).2, (hs _).1⟩
    have hy : ((u⁻¹ * x : D.datum.group) : ComplexGL S.L.untwisted.n × S.W).2 = 1 := by
      change ((u : ComplexGL S.L.untwisted.n × S.W).2)⁻¹ *
        (x : ComplexGL S.L.untwisted.n × S.W).2 = 1
      rw [show (u : ComplexGL S.L.untwisted.n × S.W).2 = (x : ComplexGL S.L.untwisted.n × S.W).2
        from (hs _).2]
      exact inv_mul_cancel _
    have hx : x = u * (u⁻¹ * x) := (mul_inv_cancel_left u x).symm
    conv_lhs => rw [hx]
    rw [hf, hfib _ hy, dualAct_one_right]
    exact mul_one (f u)
  have hcc : IsContinuousDualCocycle F S.projection.toMonoidHom C.torus.Z c :=
    D.isContinuousDualCocycle_of_factors f c hf hcont hfc
  have hext : C.IsExtensionParameter PZt PZ c := by
    intro x
    rw [← hfc x, hfdef x]
    exact (inv_mul_cancel_right (G := DualTorus F C.torus.Z) _ _).symm
  refine ⟨⟨pair C.torus.Z c, hpair.automorphic C.torus.Z c hcc⟩, ⟨c, hext, fun _ => rfl⟩, ?_⟩
  rintro χ₀ ⟨c₀, hc₀, hχ₀⟩ y
  have hker : A.IsKernelParameter P
      (fun w => (c w).comp (cocharacterMap F (AlgebraicClosure F) C.inject).toMultiplicative) := by
    intro x
    rw [← hKC (A.embeddingPoint x), hext x, MonoidHom.mul_comp, comp_project_comp_inject]
    exact mul_one (M := DualTorus F A.Kernel) _
  have hc := hc₀.unique hker
  subst hc
  rw [hχ₀ y]
  exact (hpair.natural A.Kernel C.torus.Z C.inject c hcc y).symm

end Langlands.Endoscopy.Global

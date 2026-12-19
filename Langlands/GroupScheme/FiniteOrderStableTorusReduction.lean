import Langlands.GroupScheme.FiniteOrderStableTorusStatement
import Langlands.GroupScheme.FiniteOrderStableMaximalTorusStatement
import Langlands.GroupScheme.EndomorphismFixedSubgroup
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.Torus.ImageProof
import Langlands.GroupScheme.Rational.MaximalTorusFiniteType
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof

/-! # A stable torus through a fixed point, from a stable maximal torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace FiniteOrderStableTorusReduction

section General

variable {S : Scheme.{u}}

/-- A homomorphism of group schemes whose underlying morphism is a monomorphism can be
cancelled on the right. -/
theorem cancel_of_mono {X Y Z : GroupScheme S} (f : Y ⟶ Z) (hf : Mono f.hom.hom)
    {a b : X ⟶ Y} (h : a ≫ f = b ≫ f) : a = b := by
  have h' : a.hom.hom ≫ f.hom.hom = b.hom.hom ≫ f.hom.hom := by
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, h]
  have h'' : a.hom.hom = b.hom.hom := (cancel_mono f.hom.hom).mp h'
  exact hom_ext_points fun T x => by rw [h'']

/-- The constant family of a base point, evaluated on the base itself, is that point. -/
theorem constantPoint_base (G : GroupScheme S) (g : Over.mk (𝟙 S) ⟶ G.X) :
    G.constantPoint g (Over.mk (𝟙 S)) = g := by
  have e : (Over.homMk (Over.mk (𝟙 S)).hom (by simp) :
      Over.mk (𝟙 S) ⟶ Over.mk (𝟙 S)) = 𝟙 _ := by
    ext
    simp
  rw [constantPoint, e, Category.id_comp]

/-- Inner automorphisms of a commutative group scheme are trivial. -/
theorem innerIso_hom_eq_id_of_comm (T₀ : CommGroupScheme S)
    (g : Over.mk (𝟙 S) ⟶ T₀.toGrp.X) : (innerIso T₀.toGrp g).hom = 𝟙 T₀.toGrp := by
  apply hom_ext_points
  intro T x
  rw [comp_innerIso_hom, mul_comm (constantPoint T₀.toGrp g T) x, mul_assoc,
    mul_inv_cancel, mul_one]
  rfl

end General

variable {K : Type u} [Field K]

/-- **The stable torus inside a group with a central point.** Let `h : H ⟶ G` be a closed
subgroup with `H` smooth, affine and connected over an algebraically closed field of
characteristic zero, `α` an automorphism of `G` that restricts to an automorphism `αH` of `H`
of finite order `m`, and `sH` a central `K`-point of `H` lying in the image of a torus. If
every finite-order automorphism of such a group stabilizes a maximal torus, then a closed
torus of `G` contained in `H`, stable under `α`, passes through the image of `sH`. -/
theorem exists_stableTorus_of_central [IsAlgClosed K] [CharZero K]
    (hstable : FiniteOrderStableMaximalTorusStatement.{u})
    {G H : GroupScheme (Spec (CommRingCat.of K))} [Smooth H.X.hom] [IsAffineHom H.X.hom]
    [ConnectedSpace H.X.left] (h : H ⟶ G) (hh : IsClosedSubgroup h)
    (α : Aut G) (αH : Aut H) (m : ℕ) (hm : 0 < m) (hαHm : αH ^ m = 1)
    (hαH : αH.asIso.hom ≫ h = h ≫ α.asIso.hom)
    (sH : rationalPoints H) (hsH : (innerIso H sH).hom = 𝟙 H)
    (E : GroupScheme (Spec (CommRingCat.of K))) (hE : IsTorus E) (e : E ⟶ H)
    (hsE : sH ∈ (rationalPoints.map e).range) :
    ∃ (A : CommGroupScheme (Spec (CommRingCat.of K))) (i : A.toGrp ⟶ G) (β : A ⟶ A),
      IsTorus A.toGrp ∧ IsClosedSubgroup i ∧
        CommGroupScheme.groupHom β ≫ i = i ≫ α.asIso.hom ∧
        sH ≫ h.hom.hom ∈ (rationalPoints.map i).range := by
  obtain ⟨T, j, β, hj, hβ⟩ := hstable K H αH m hm hαHm
  obtain ⟨Z, jZ, f, hZ, hjZ, hf⟩ := torusImageClosedTorusStatement K H E hE e
  obtain ⟨M, jM, hM, f', hf'⟩ := exists_maximalTorus_extension_of_finiteType H jZ hZ hjZ
  obtain ⟨g, φ, hg⟩ := maximalTorusConjugacy K H M T jM j hM hj
  obtain ⟨t, ht⟩ := hsE
  rw [rationalPoints.map_apply] at ht
  -- The central point `sH` is fixed by conjugation by `g`.
  have hfix : sH ≫ (innerIso H g).hom.hom.hom = sH := by
    have h1 : g ≫ (innerIso H sH).hom.hom.hom = g := by
      rw [hsH, Grp.id_hom_hom, Category.comp_id]
    rw [comp_innerIso_hom, constantPoint_base] at h1
    rw [comp_innerIso_hom, constantPoint_base]
    have h2 : sH * g = g * sH := mul_inv_eq_iff_eq_mul.mp h1
    rw [← h2, mul_inv_cancel_right]
  have hjM : sH = (t ≫ f.hom.hom ≫ f'.hom.hom) ≫ jM.hom.hom := by
    rw [← ht, ← hf, ← hf']
    simp only [Grp.comp_hom_hom, Category.assoc]
  have hg' : jM.hom.hom ≫ (innerIso H g).hom.hom.hom =
      (CommGroupScheme.groupHom φ.hom).hom.hom ≫ j.hom.hom := by
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hg]
  have hjT : sH = (t ≫ f.hom.hom ≫ f'.hom.hom ≫
      (CommGroupScheme.groupHom φ.hom).hom.hom) ≫ j.hom.hom := by
    calc sH = sH ≫ (innerIso H g).hom.hom.hom := hfix.symm
      _ = _ := by
        rw [hjM]
        simp only [Category.assoc, hg']
  refine ⟨T, j ≫ h, β, hj.1, hj.2.1.comp hh, ?_, ?_⟩
  · rw [← Category.assoc, hβ, Category.assoc, hαH, Category.assoc]
  · refine ⟨t ≫ f.hom.hom ≫ f'.hom.hom ≫ (CommGroupScheme.groupHom φ.hom).hom.hom, ?_⟩
    rw [rationalPoints.map_apply]
    conv_rhs => rw [hjT]
    simp only [Grp.comp_hom_hom, Category.assoc]

/-- **Reduction to a stable maximal torus.** If every automorphism of finite order of a smooth
connected affine group over an algebraically closed field of characteristic zero stabilizes a
maximal torus, then for every finite-order automorphism `α` of a connected reductive group `G`
and every `α`-fixed `K`-point `s` of `G` lying in the image of a torus, there is a closed
`α`-stable torus of `G` through `s`. -/
theorem finiteOrderStableTorus_of_stableMaximalTorus
    (hstable : FiniteOrderStableMaximalTorusStatement.{u}) :
    FiniteOrderStableTorusStatement.{u} := by
  intro K _ _ _ G hG α m hm hαm s hs hsT
  obtain ⟨T₀, i₀, hT₀, t₀, ht₀⟩ := hsT
  rw [rationalPoints.map_apply] at ht₀
  let := hG.smooth
  let := hG.isAffineHom
  let := hG.connectedSpace
  -- The fixed subgroup `C` of conjugation by `s`: the centralizer of `s`.
  obtain ⟨C, c, hcF, hcC⟩ := endomorphismFixedSubgroup_isClosedRepresentable (G.innerIso s).hom
  have : IsAffineHom C.X.hom := hcC.isAffineHom
  have : LocallyOfFiniteType C.X.hom := hcC.locallyOfFiniteType
  have : Smooth C.X.hom := affineCartierSmooth K C inferInstance inferInstance
  have hcι : c ≫ (G.innerIso s).hom = c :=
    (range_le_endomorphismFixedSubgroup_iff _ c).mp (le_of_eq hcF.2)
  -- Endomorphisms of `G` fixing `s` commute with conjugation by `s`.
  have hcomm : ∀ f : G ⟶ G, s ≫ f.hom.hom = s →
      (G.innerIso s).hom ≫ f = f ≫ (G.innerIso s).hom := by
    intro f hf
    rw [innerIso_hom_comp, hf]
  have hs' : s ≫ α.asIso.inv.hom.hom = s := by
    calc s ≫ α.asIso.inv.hom.hom = (s ≫ α.asIso.hom.hom.hom) ≫ α.asIso.inv.hom.hom := by
          rw [hs]
      _ = s := by
          rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom,
            Category.comp_id]
  have hlift : ∀ f : G ⟶ G, s ≫ f.hom.hom = s →
      SubgroupFunctor.range (c ≫ f) ≤ endomorphismFixedSubgroup (G.innerIso s).hom := by
    intro f hf
    rw [range_le_endomorphismFixedSubgroup_iff, Category.assoc, ← hcomm f hf,
      ← Category.assoc, hcι]
  -- The restriction of `α` to `C`.
  let a : C ⟶ C := hcF.liftOfLE (c ≫ α.asIso.hom) (hlift _ hs)
  let b : C ⟶ C := hcF.liftOfLE (c ≫ α.asIso.inv) (hlift _ hs')
  have ha : a ≫ c = c ≫ α.asIso.hom := hcF.liftOfLE_comp _ _
  have hb : b ≫ c = c ≫ α.asIso.inv := hcF.liftOfLE_comp _ _
  let eC : C ≅ C :=
    { hom := a
      inv := b
      hom_inv_id := cancel_of_mono c hcF.1 (by
        rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, Category.id_comp])
      inv_hom_id := cancel_of_mono c hcF.1 (by
        rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.id_comp]) }
  -- The identity component `H` of `C` and its inclusion `h` into `G`.
  have hmono : Mono (identityComponentι C ≫ c).hom.hom := by
    have : Mono c.hom.hom := hcF.1
    rw [Grp.comp_hom_hom]
    infer_instance
  let αH : Aut (identityComponent C) := Aut.of (IdentityComponent.mapIso eC)
  have hαH : αH.asIso.hom ≫ (identityComponentι C ≫ c) =
      (identityComponentι C ≫ c) ≫ α.asIso.hom := by
    change (IdentityComponent.mapIso eC).hom ≫ identityComponentι C ≫ c = _
    rw [IdentityComponent.mapIso_hom_identityComponentι_assoc]
    change identityComponentι C ≫ a ≫ c = _
    rw [ha, Category.assoc]
  have hpow : ∀ n : ℕ, (αH ^ n).asIso.hom ≫ (identityComponentι C ≫ c) =
      (identityComponentι C ≫ c) ≫ (α ^ n).asIso.hom := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Aut.mul_asIso, Aut.mul_asIso, Iso.trans_hom, Iso.trans_hom,
        Category.assoc, ih, ← Category.assoc, hαH, Category.assoc]
  have hαHm : αH ^ m = 1 := by
    apply Aut.ext
    apply Iso.ext
    apply cancel_of_mono _ hmono
    rw [hpow m, hαm]
    simp
  -- The torus through `s` lies in `C`, and then in its identity component.
  have hi₀ : i₀ ≫ (G.innerIso s).hom = i₀ := by
    rw [← ht₀, ← innerIso_hom_comp, innerIso_hom_eq_id_of_comm, Category.id_comp]
  have : ConnectedSpace T₀.toGrp.X.left := hT₀.connectedSpace
  let i₀C : T₀.toGrp ⟶ C :=
    hcF.liftOfLE i₀ ((range_le_endomorphismFixedSubgroup_iff _ i₀).mpr hi₀)
  let i₀H : T₀.toGrp ⟶ identityComponent C := IdentityComponent.factor C i₀C
  have hi₀H : i₀H ≫ (identityComponentι C ≫ c) = i₀ := by
    rw [← Category.assoc, IdentityComponent.factor_identityComponentι]
    exact hcF.liftOfLE_comp _ _
  have hsH : (t₀ ≫ i₀H.hom.hom) ≫ (identityComponentι C ≫ c).hom.hom = s := by
    rw [Category.assoc, ← Grp.comp_hom_hom, hi₀H, ht₀]
  -- The image of `s` in `H` is central.
  have hcentral : (innerIso (identityComponent C) (t₀ ≫ i₀H.hom.hom)).hom =
      𝟙 (identityComponent C) := by
    apply cancel_of_mono _ hmono
    rw [innerIso_hom_comp, hsH, Category.assoc, hcι, Category.id_comp]
  obtain ⟨A, i, β, hA, hi, hβ, hsA⟩ := exists_stableTorus_of_central hstable
    (identityComponentι C ≫ c)
    ((IdentityComponent.isClosedSubgroup_identityComponentι C).comp hcC)
    α αH m hm hαHm hαH (t₀ ≫ i₀H.hom.hom) hcentral T₀.toGrp hT₀ i₀H ⟨t₀, rfl⟩
  rw [hsH] at hsA
  exact ⟨A, i, β, hA, hi, hβ, hsA⟩

end FiniteOrderStableTorusReduction

end Langlands.GroupScheme

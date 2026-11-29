import Langlands.GroupScheme.Dynamic.ConnectedProof
import Langlands.GroupScheme.Rational.CentralizerRootSupport
import Langlands.GroupScheme.Rational.DerivedLeviCocharacterSpan
import Langlands.LinearAlgebra.CartanE6ComplementaryTypeA2

/-! # The complementary A₂ pinning of the two long-arm chains of E₆ -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.CartanE6Root Langlands.LinearAlgebra Langlands.RootReflectionCoefficients
open scoped BigOperators

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000

variable {k : Type u} [Field k] {G M D C A : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom D.X.hom] [LocallyOfFiniteType D.X.hom]
  [IsAffineHom A.X.hom] [LocallyOfFiniteType A.X.hom]

/-- The complementary derived group of type A₂, retaining its actual
lift to the original maximal torus and the two integral coweight generators. -/
structure TypeE6ComplementaryLeviPinning
    (p : SplitPinning G) (e : p.base.support ≃ Fin 6) (c : C ⟶ G) (l : A ⟶ C) where
  pinning : SplitPinning A
  numbering : pinning.base.support ≃ Fin 2
  cartan_eq : ∀ a b, pinning.rootDatum.pairing a.val b.val =
    CartanMatrix.A 2 (numbering a) (numbering b)
  torusMap : pinning.torus ⟶ p.torus
  square : CommGroupScheme.groupHom torusMap ≫ p.inclusion = pinning.inclusion ≫ l ≫ c
  shortArmCoweight : cocharacterLattice pinning.torus
  centerCoweight : cocharacterLattice pinning.torus
  span_eq : Submodule.span ℤ {shortArmCoweight, centerCoweight} = ⊤
  shortArm_pairing : ∀ a : p.base.support,
    p.rootDatum.root' a.val (shortArmCoweight ≫ torusMap) = if e a = 1 then 1 else 0
  center_pairing : ∀ a : p.base.support,
    p.rootDatum.root' a.val (centerCoweight ≫ torusMap) = if e a = 3 then 1 else 0

private def faceEquiv : Fin 2 ≃ {i : Fin 6 // i ∈ shortArmAndCenter} :=
  Equiv.ofBijective (fun i => if i = 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩) (by decide)

private theorem face_cartan (i j : Fin 2) :
    CartanMatrix.E 6 (faceEquiv i).val (faceEquiv j).val = CartanMatrix.A 2 i j := by
  fin_cases i <;> fin_cases j <;> decide

omit [LocallyOfFiniteType G.X.hom] in
private theorem root_pairing_zero_of_simple_pairing_zero
    (p : SplitPinning G) (B : p.rootDatum.Base)
    (η x : cocharacterLattice p.torus) (hη : ∀ i ∈ B.support, 0 ≤ p.rootDatum.root' i η)
    (hx : ∀ i ∈ B.support, p.rootDatum.root' i η = 0 → p.rootDatum.root' i x = 0)
    {r : p.rootIndex} (hr : p.rootDatum.root' r η = 0) : p.rootDatum.root' r x = 0 := by
  let P := p.rootDatum
  let f := P.toLinearMap.flip η
  let g := P.toLinearMap.flip x
  have hspan := coroot_span_zero_eq_span_simple P.flip B.flip f hη
  have hrmem : P.root r ∈
      Submodule.span ℤ (P.flip.coroot '' {i | i ∈ B.flip.support ∧ f (P.flip.coroot i) = 0}) := by
    rw [← hspan]
    exact Submodule.subset_span ⟨r, hr, rfl⟩
  have hker : Submodule.span ℤ (P.flip.coroot '' {i | i ∈ B.flip.support ∧ f (P.flip.coroot i) = 0})
      ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact hx i hi.1 hi.2
  exact hker hrmem

private theorem SplitPinning.centralizer_eq_torusCentralizer_of_pairings
    (p : SplitPinning G) (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (hT : IsSplitTorus T.toGrp) (f : T ⟶ p.torus) (η : cocharacterLattice p.torus)
    (hη : ∃ x : cocharacterLattice T, x ≫ f = η)
    (hz : ∀ r : p.rootIndex, p.rootDatum.root' r η = 0 →
      ∀ x : cocharacterLattice T, p.rootDatum.root' r (x ≫ f) = 0) :
    Dynamic.centralizer (CommGroupScheme.groupHom η ≫ p.inclusion) =
      torusCentralizer (CommGroupScheme.groupHom f ≫ p.inclusion) := by
  let t := CommGroupScheme.groupHom f ≫ p.inclusion
  let x := centralizingCocharacter hT t
  have ht : Dynamic.centralizer (CommGroupScheme.groupHom (x ≫ f) ≫ p.inclusion) =
      torusCentralizer t := by
    change Dynamic.centralizer ((CommGroupScheme.groupHom x ≫ CommGroupScheme.groupHom f) ≫
      p.inclusion) = _
    rw [Category.assoc]
    exact centralizingCocharacter_spec hT t
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : ConnectedSpace G.X.left := p.isConnectedReductive.connectedSpace
  apply le_antisymm
  · rw [← ht]
    apply dynamicCentralizer_le_of_root_zero_imp dynamicConnected p.isSplitTorus p.inclusion η (x ≫ f)
    intro α hα hzero
    rw [relativeRoots_eq_roots, ← p.isRootDatum.2.1] at hα
    obtain ⟨r, rfl⟩ := hα
    rw [← p.isRootDatum.1] at hzero ⊢
    exact hz r hzero x
  · obtain ⟨y, hy⟩ := hη
    have heq : CommGroupScheme.groupHom η ≫ p.inclusion = CommGroupScheme.groupHom y ≫ t := by
      rw [← hy]
      change (CommGroupScheme.groupHom y ≫ CommGroupScheme.groupHom f) ≫ p.inclusion =
        CommGroupScheme.groupHom y ≫ (CommGroupScheme.groupHom f ≫ p.inclusion)
      rw [Category.assoc]
    rw [heq]
    exact torusCentralizer_le_dynamicCentralizer t (CommGroupScheme.groupHom y)

/-- The derived centralizer of the standard two-chain derived torus is
simply connected of type A₂, with the explicitly paired torus generators. -/
theorem SplitPinning.exists_complementaryLeviPinning
    (p : SplitPinning G) (e : p.base.support ≃ Fin 6)
    (hE : ∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 6 (e a) (e b))
    (hsc : IsSimplyConnected G) (ν : cocharacterLattice p.torus) (m : ℤ) (hm : 0 < m)
    (hν : ∀ a : p.base.support, p.rootDatum.root' a.val ν = if e a ∈ shortArmAndCenter then m else 0)
    (j : M ⟶ G) (i : D ⟶ M)
    (hj : (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ p.inclusion)).IsRepresentedBy j)
    (hi : IsDerivedSubgroup i) (R : StandardLeviDerivedPinning p ν j i)
    (c : C ⟶ G) (l : A ⟶ C)
    (hc : (torusCentralizer (R.pinning.inclusion ≫ i ≫ j)).IsRepresentedBy c)
    (hl : IsDerivedSubgroup l) :
    IsSimplyConnected A ∧ Nonempty (TypeE6ComplementaryLeviPinning p e c l) := by
  classical
  let P := p.rootDatum
  let a (i : Fin 6) : p.rootIndex := (e.symm i).val
  have hcart (i j : Fin 6) : P.pairing (a i) (a j) = CartanMatrix.E 6 i j := by
    simpa only [a, e.apply_symm_apply] using hE (e.symm i) (e.symm j)
  obtain ⟨w, hηval, hOrth, h1, h3⟩ := exists_complementary_typeA2_reflection P a hcart
  let B := p.base.map w
  let v : p.base.support ≃ B.support := p.base.supportMapEquiv w
  let e' : B.support ≃ Fin 6 := v.symm.trans e
  let p' : SplitPinning G :=
    { p with
      base := B
      pinning := RootPinning.ofSplitMaximalTorus p.isConnectedReductive p.isSplitTorus
        p.inclusion p.isMaximalTorus P p.isRootDatum B }
  let η := combination P.flip a complementaryCoweightCoefficients
  have href (b : B.support) : b.val = w.indexEquiv (a (e' b)) := by
    change b.val = w.indexEquiv (e.symm (e (v.symm b))).val
    rw [e.symm_apply_apply]
    exact congrArg Subtype.val (v.apply_symm_apply b).symm
  have hη (b : B.support) : P.root' b.val η = if e' b ∈ shortArmAndCenter then 0 else 1 :=
    (congrArg (fun r => P.root' r η) (href b)).trans (hηval (e' b))
  have hnν (b : p.base.support) : 0 ≤ P.root' b.val ν := by
    rw [hν]
    split <;> omega
  have hnη (b : p'.base.support) : 0 ≤ P.root' b.val η := by
    rw [hη b]
    split <;> decide
  obtain ⟨_, hscD⟩ := p.standardLeviDerivedPinning ν hnν j hj i hi
  let f := RealTorusSpace.cocharacterMapInt R.torusMap
  have hRange := R.range_cocharacterMapInt_eq_span_simple (hscD hsc) hnν hj hi
  have hνzero (b : p.base.support) : P.root' b.val ν = 0 ↔ e b ∉ shortArmAndCenter := by
    rw [hν]
    by_cases hb : e b ∈ shortArmAndCenter <;> simp [hb, hm.ne']
  have hηrange : η ∈ LinearMap.range f := by
    rw [show LinearMap.range f = _ from hRange]
    change (∑ q, complementaryCoweightCoefficients q • P.coroot (a q)) ∈ _
    apply Submodule.sum_mem
    intro q _
    by_cases hq : q ∈ shortArmAndCenter
    · rw [complementaryCoweightCoefficients_eq_zero hq, zero_smul]
      exact zero_mem _
    · have hzq := (hνzero (e.symm q)).mpr (by simpa only [e.apply_symm_apply] using hq)
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨a q, ⟨(e.symm q).property, hzq⟩, rfl⟩)
  have hz (r : p.rootIndex) (hr : P.root' r η = 0) (x : cocharacterLattice R.pinning.torus) :
      P.root' r (x ≫ R.torusMap) = 0 := by
    apply root_pairing_zero_of_simple_pairing_zero p B η _ (fun b hb => hnη ⟨b, hb⟩) _ hr
    intro b hb hzero
    let b' : B.support := ⟨b, hb⟩
    have hmem : e' b' ∈ shortArmAndCenter := by
      by_contra hnot
      have h := hη b'
      rw [ite_eq_right hnot] at h
      exact one_ne_zero (h.symm.trans hzero)
    have hker : LinearMap.range f ≤ LinearMap.ker (P.root' b) := by
      rw [show LinearMap.range f = _ from hRange]
      apply Submodule.span_le.mpr
      rintro _ ⟨r', ⟨hr', hz'⟩, rfl⟩
      let d' : p.base.support := ⟨r', hr'⟩
      have hd' : r' = a (e d') := by simp [a, d']
      change P.pairing b r' = 0
      rw [show b = w.indexEquiv (a (e' b')) from href b', hd']
      exact hOrth _ _ hmem ((hνzero d').mp hz')
    exact hker ⟨x, rfl⟩
  have hcent := p.centralizer_eq_torusCentralizer_of_pairings R.pinning.torus
    R.pinning.isSplitTorus R.torusMap η hηrange hz
  have hc' : (Dynamic.centralizer (CommGroupScheme.groupHom η ≫ p'.inclusion)).IsRepresentedBy c := by
    change (Dynamic.centralizer (CommGroupScheme.groupHom η ≫ p.inclusion)).IsRepresentedBy c
    rw [hcent, R.square]
    exact hc
  obtain ⟨⟨Q⟩, hscA⟩ := p'.standardLeviDerivedPinning η hnη c hc' l hl
  let q := Q.pinning
  let H := RealTorusSpace.cocharacterMapInt Q.torusMap
  have hscA := hscA hsc
  have hzη (b : B.support) : P.root' b.val η = 0 ↔ e' b ∈ shortArmAndCenter := by
    rw [hη]
    by_cases hb : e' b ∈ shortArmAndCenter <;> simp [hb]
  let vA := Q.vertices.trans (e'.subtypeEquiv hzη)
  let eA : q.base.support ≃ Fin 2 := vA.trans faceEquiv.symm
  have hCA (a b : q.base.support) :
      q.rootDatum.pairing a.val b.val = CartanMatrix.A 2 (eA a) (eA b) := by
    rw [Q.cartan_eq, href, href, w.toHom.pairing, hcart]
    have hnumber (t : q.base.support) : (faceEquiv (eA t)).val = e' (Q.vertices t).val :=
      congrArg Subtype.val (faceEquiv.apply_symm_apply (vA t))
    rw [← hnumber a, ← hnumber b, face_cartan]
  let r1 := w.indexEquiv (a 1)
  let r3 := w.indexEquiv (a 3)
  have hset : {r | r ∈ B.support ∧ P.root' r η = 0} = {r1, r3} := by
    ext r
    constructor
    · rintro ⟨hr, hzr⟩
      let b : B.support := ⟨r, hr⟩
      have hmem : e' b = 1 ∨ e' b = 3 := by
        simpa only [shortArmAndCenter, Finset.mem_insert, Finset.mem_singleton] using (hzη b).mp hzr
      change r = r1 ∨ r = r3
      exact hmem.imp (fun h => (href b).trans (congrArg (fun t => w.indexEquiv (a t)) h))
        (fun h => (href b).trans (congrArg (fun t => w.indexEquiv (a t)) h))
    · intro hr
      have hmake (i : Fin 6) (hi : i ∈ shortArmAndCenter) :
          w.indexEquiv (a i) ∈ B.support ∧ P.root' (w.indexEquiv (a i)) η = 0 := by
        exact ⟨(v (e.symm i)).property, by rw [hηval i, ite_eq_left hi]⟩
      rcases hr with rfl | hr
      · exact hmake 1 (by decide)
      · change r = r3 at hr
        rw [hr]
        exact hmake 3 (by decide)
  have hRangeA : LinearMap.range H = Submodule.span ℤ {P.coroot r1, P.coroot r3} := by
    change LinearMap.range (RealTorusSpace.cocharacterMapInt Q.torusMap) = _
    rw [Q.range_cocharacterMapInt_eq_span_simple hscA hnη hc' hl]
    change Submodule.span ℤ (P.coroot '' {r | r ∈ B.support ∧ P.root' r η = 0}) = _
    rw [hset, Set.image_insert_eq, Set.image_singleton]
  have hmem1 : P.coroot r1 ∈ LinearMap.range H := by
    rw [hRangeA]
    exact Submodule.subset_span (by simp)
  have hmem3 : P.coroot r3 ∈ LinearMap.range H := by
    rw [hRangeA]
    exact Submodule.subset_span (by simp)
  obtain ⟨a1, ha1⟩ := hmem1
  obtain ⟨a3, ha3⟩ := hmem3
  let η1 := a1 + a3
  let η3 := a1 + (2 : ℕ) • a3
  have hη1 : H η1 = P.coroot r1 + P.coroot r3 := by simp [η1, ha1, ha3]
  have hη3 : H η3 = P.coroot r1 + (2 : ℕ) • P.coroot r3 := by simp [η3, ha1, ha3]
  have hs : Submodule.span ℤ {η1, η3} = ⊤ := by
    let V := Submodule.span ℤ ({η1, η3} : Set (cocharacterLattice q.torus))
    have hη1V : η1 ∈ V := Submodule.subset_span (by simp)
    have hη3V : η3 ∈ V := Submodule.subset_span (by simp)
    have ha3V : a3 ∈ V := by
      rw [show a3 = η3 - η1 by dsimp only [η3, η1]; abel]
      exact V.sub_mem hη3V hη1V
    have ha1V : a1 ∈ V := by
      rw [show a1 = η1 - a3 by dsimp only [η1]; abel]
      exact V.sub_mem hη1V ha3V
    have hh : LinearMap.range H ≤ V.map H := by
      rw [hRangeA]
      apply Submodule.span_le.mpr
      intro y hy
      rcases hy with rfl | hy
      · exact ⟨a1, ha1V, ha1⟩
      · change y = P.coroot r3 at hy
        exact ⟨a3, ha3V, ha3.trans hy.symm⟩
    let : Mono (CommGroupScheme.groupHom Q.torusMap).hom.hom.left := Q.torusMap_closed.mono
    have hinj : Function.Injective H := RealTorusSpace.cocharacterMapInt_injective Q.torusMap
    apply top_unique
    intro x _
    obtain ⟨y, hy, hyx⟩ := hh ⟨x, rfl⟩
    exact (hinj hyx) ▸ hy
  refine ⟨hscA, ⟨⟨q, eA, hCA, Q.torusMap, Q.square, η1, η3, hs, ?_, ?_⟩⟩⟩
  · intro b
    change P.root' b.val (H η1) = _
    rw [hη1]
    simpa only [r1, r3, a, e.symm_apply_apply] using h1 (e b)
  · intro b
    change P.root' b.val (H η3) = _
    rw [hη3]
    simpa only [r1, r3, a, e.symm_apply_apply] using h3 (e b)

/-- The torus of the two-chain derived Levi has a complementary simply
connected derived centralizer with a numbered A₂ pinning. -/
def TypeE6ComplementaryLeviPinningStatement : Prop :=
  ∀ (k : Type u) [Field k] (G M D C A : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom D.X.hom] [LocallyOfFiniteType D.X.hom]
    [IsAffineHom A.X.hom] [LocallyOfFiniteType A.X.hom]
    (p : SplitPinning G) (e : p.base.support ≃ Fin 6),
    (∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 6 (e a) (e b)) →
    IsSimplyConnected G → ∀ (ν : cocharacterLattice p.torus) (m : ℤ), 0 < m →
    (∀ a : p.base.support, p.rootDatum.root' a.val ν = if e a ∈ shortArmAndCenter then m else 0) →
    ∀ (j : M ⟶ G) (i : D ⟶ M),
    (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ p.inclusion)).IsRepresentedBy j →
    IsDerivedSubgroup i → ∀ (R : StandardLeviDerivedPinning p ν j i) (c : C ⟶ G) (l : A ⟶ C),
    (torusCentralizer (R.pinning.inclusion ≫ i ≫ j)).IsRepresentedBy c →
    IsDerivedSubgroup l →
    IsSimplyConnected A ∧ Nonempty (TypeE6ComplementaryLeviPinning p e c l)

theorem typeE6ComplementaryLeviPinning : TypeE6ComplementaryLeviPinningStatement.{u} := by
  intro k _ G M D C A _ _ _ _ _ _ p e hE hsc ν m hm hν j i hj hi R c l hc hl
  exact p.exists_complementaryLeviPinning e hE hsc ν m hm hν j i hj hi R c l hc hl

end Langlands.GroupScheme

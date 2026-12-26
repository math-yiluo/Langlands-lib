import Langlands.Stabilization.Local.WeightedReal.RealRegular
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.GroupScheme.Absolute.BorelTransport
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Dynamic.AffineRepresentability

/-! # Common strongly regular points in a real twisted Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer LeviCentralizerProof
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

local notation "𝕊" => Spec (CommRingCat.of ℝ)
set_option quotPrecheck false in
local notation "𝕋" => (Gm 𝕊).toGrp
variable {G M : GroupScheme 𝕊} {α : G ≅ G} {β : M ≅ M}

/-- A rational transporter transports both the Borel pair and the whole
centralizer, including its component group. -/
theorem regularModel_conj {p : rationalPoints M} (R : RegularModel β p)
    (x : rationalPoints M) : Nonempty (RegularModel β ((rationalTwist β).conj x p)) := by
  let q := (rationalTwist β).conj x p
  let a := M.innerIso x
  have ha := adjointAt_conj β x p
  have hs : TwistedSemisimple β q := by
    let b := GroupScheme.baseChange (toAlgebraicClosure ℝ)
    let t := b.mapIso a
    have ht : t.inv ≫ (b.mapIso (adjointAt β q)).hom = (b.mapIso (adjointAt β p)).hom ≫ t.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc]
      have hh : (b.mapIso (adjointAt β q)).hom ≫ t.hom = t.hom ≫ (b.mapIso (adjointAt β p)).hom := by
        have he := congrArg b.map ha
        rw [Functor.map_comp, Functor.map_comp] at he
        exact he
      rw [← hh, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    obtain ⟨B, T, i, j, ⟨hi, hj, f, hf⟩, e, d, hbe, hjd⟩ := R.semisimple
    refine ⟨B, T, i ≫ t.inv, j ≫ t.inv,
      ⟨hi.comp_iso t.symm, hj.comp_iso t.symm, f, by rw [← Category.assoc, hf]⟩, e, d, ?_, ?_⟩
    · change (i ≫ t.inv) ≫ (b.mapIso (adjointAt β q)).hom = _
      rw [Category.assoc, ht, ← Category.assoc, hbe, Category.assoc]
    · change (j ≫ t.inv) ≫ (b.mapIso (adjointAt β q)).hom = _
      rw [Category.assoc, ht, ← Category.assoc, hjd, Category.assoc]
  have hf : SubgroupFunctor.comap a.hom (endomorphismFixedSubgroup (adjointAt β p).hom) =
      endomorphismFixedSubgroup (adjointAt β q).hom := by
    refine SubgroupFunctor.ext fun U => Subgroup.ext fun y => ?_
    have : IsIso a.hom.hom.hom := (Grp.forget _).map_isIso a.hom
    rw [SubgroupFunctor.mem_comap, mem_endomorphismFixedSubgroup, mem_endomorphismFixedSubgroup,
      Category.assoc, ← Grp.comp_hom_hom, ← ha, Grp.comp_hom_hom, ← Category.assoc, cancel_mono]
  have hr := R.represents.comp_iso a.symm
  rw [Iso.symm_inv, hf] at hr
  exact ⟨{
    semisimple := hs
    Z := R.Z
    i := R.i ≫ a.inv
    represents := hr
    commutative := R.commutative
    torus := R.torus }⟩

variable (L : MW.LeviSpace α)

private theorem restrictOrigin :
    L.origin.actM.hom ≫ L.m = L.m ≫ (adjointAt α L.origin.z).hom := by
  rw [MW.ParabolicPair.m, ← Category.assoc, L.origin.restrictM, Category.assoc,
    L.origin.restrictP, Category.assoc]

private theorem preservesParabolic (χ : 𝕋 ⟶ G)
    (hP : SubgroupFunctor.range L.i = Dynamic.parabolic χ) :
    SubgroupFunctor.range L.i = Dynamic.parabolic (χ ≫ (adjointAt α L.origin.z).hom) := by
  let τ := adjointAt α L.origin.z
  have hmem {T : Over 𝕊} {x : T ⟶ G.X} {f : L.P ⟶ L.P} {g : G ⟶ G}
      (he : f ≫ L.i = L.i ≫ g) (hx : x ∈ (SubgroupFunctor.range L.i).carrier T) :
      x ≫ g.hom.hom ∈ (SubgroupFunctor.range L.i).carrier T := by
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact SubgroupFunctor.mem_range.mpr ⟨y ≫ f.hom.hom, by
      rw [Category.assoc, ← Grp.comp_hom_hom, he, Grp.comp_hom_hom, Category.assoc]⟩
  apply le_antisymm
  · intro T x hx
    have hy := hmem (inv_square L.origin.restrictP) hx
    rw [hP] at hy
    have h := Dynamic.parabolic_le_comap χ τ.hom T hy
    change (x ≫ τ.inv.hom.hom) ≫ τ.hom.hom.hom ∈ (Dynamic.parabolic (χ ≫ τ.hom)).carrier T at h
    simpa only [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom,
      Category.comp_id] using h
  · intro T x hx
    have h := Dynamic.parabolic_le_comap (χ ≫ τ.hom) τ.inv T hx
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← hP] at h
    have hy := hmem L.origin.restrictP (x := x ≫ τ.inv.hom.hom) h
    change (x ≫ τ.inv.hom.hom) ≫ τ.hom.hom.hom ∈ (SubgroupFunctor.range L.i).carrier T at hy
    simpa only [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom,
      Category.comp_id] using hy

open CommGroupScheme in
/-- Sum the orbit of a defining cocharacter inside the split component.
Only the two algebraic restriction squares of the Levi space are used. -/
private theorem invariantDefining (hb : FiniteGeometricOuterOrder L.origin.actM) :
    ∃ ψ : 𝕋 ⟶ L.M, IsCentral ψ ∧ ψ ≫ L.origin.actM.hom = ψ ∧
      SubgroupFunctor.range L.m = Dynamic.centralizer (ψ ≫ L.m) := by
  classical
  let β := L.origin.actM
  have : IsAffineHom L.M.X.hom := L.levi.isConnectedReductive.isAffineHom
  have hm := L.parabolic.isClosedSubgroup.mono_overHom
  obtain ⟨χ, hχ⟩ := (parabolicDynamic ℝ G L.reductive L.P L.i
    L.parabolic.isClosedSubgroup).mp L.parabolic
  obtain ⟨ψ, hψ, hp⟩ := L.levi.exists_centralCocharacter_of_dynamicParabolic
    L.reductive χ ⟨hm, hχ⟩
  obtain ⟨A, a, ha⟩ := (splitComponentStatement ℝ L.M L.levi.isConnectedReductive).1
  let f : ℕ → (𝕋 ⟶ L.M) := fun n => (fun u => u ≫ β.hom)^[n] ψ
  have fs (n : ℕ) : f (n+1) = f n ≫ β.hom := Function.iterate_succ_apply' _ _ _
  have hc (n : ℕ) : IsCentral (f n) := by
    induction n with
    | zero => exact hψ
    | succ n ih => rw [fs]; exact ih.comp_iso β
  have hf (n : ℕ) : ∃ v : cocharacterLattice A, groupHom v ≫ a = f n := by
    obtain ⟨v, hv⟩ := ha.exists_factor isSplitTorus_gm (hc n)
    exact ⟨Additive.ofMul v, hv⟩
  choose ν hν using hf
  have step (n : ℕ) : groupHom (ν n) ≫ a ≫ β.hom = groupHom (ν (n+1)) ≫ a := by
    rw [← Category.assoc, hν, hν, fs]
  obtain ⟨k, hk, hper⟩ := periodic β hb ψ hψ
  have he : ν k = ν 0 := by
    have : Mono a.hom.hom := ha.1.1.2.mono_overHom
    have hv : groupHom (ν k) ≫ a = groupHom (ν 0) ≫ a := by rw [hν, hν]; exact hper
    apply CommGroupScheme.hom_ext_points
    intro T x
    rw [← cancel_mono a.hom.hom, Category.assoc, Category.assoc, ← Grp.comp_hom_hom,
      ← Grp.comp_hom_hom, hv]
  have hsum : (∑ n ∈ Finset.range k, ν (n+1)) = ∑ n ∈ Finset.range k, ν n := by
    apply add_right_cancel (b := ν 0)
    rw [← Finset.sum_range_succ' ν, Finset.sum_range_succ, he]
  refine ⟨groupHom (∑ n ∈ Finset.range k, ν n) ≫ a, ha.1.2.comp _, ?_, ?_⟩
  · rw [Category.assoc, sum_shift a β ν step k, hsum]
  · refine (L.levi.centralizer_eq_of_dynamicParabolic L.reductive _ ⟨hm, ?_⟩).symm
    have hp' (n : ℕ) : SubgroupFunctor.range L.i = Dynamic.parabolic (f n ≫ L.m) := by
      induction n with
      | zero => exact hp.2
      | succ n ih =>
        rw [fs, Category.assoc, restrictOrigin, ← Category.assoc]
        exact preservesParabolic L _ ih
    rw [Category.assoc]
    apply sum_parabolic (a ≫ L.m) L.reductive ha.1.1.1 ν _ _ k hk
    intro n
    rw [← Category.assoc, hν]
    exact hp' n

private theorem restrictAt (i : M ⟶ G) (z : rationalPoints G)
    (he : β.hom ≫ i = i ≫ (adjointAt α z).hom) (p : rationalPoints M) :
    (adjointAt β p).hom ≫ i = i ≫ (adjointAt α (rationalPoints.map i p * z)).hom := by
  rw [adjointAt, Iso.trans_hom, Category.assoc, innerIso_hom_comp, ← Category.assoc, he,
    adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, rationalPoints.map_apply, innerIso_mul_hom,
    Category.assoc, Category.assoc α.hom]

/-- The invariant cocharacter factors through the full ambient centralizer.
Commutativity then puts the ambient centralizer in the Levi. -/
private theorem centralizer_le (hb : FiniteGeometricOuterOrder L.origin.actM)
    (p : rationalPoints L.M)
    (R : RegularModel α (rationalPoints.map L.m p * L.origin.z)) :
    SubgroupFunctor.range R.i ≤ SubgroupFunctor.range L.m := by
  obtain ⟨ψ, hc, he, hp⟩ := invariantDefining L hb
  have hs : (ψ ≫ L.m) ≫ (adjointAt α (rationalPoints.map L.m p * L.origin.z)).hom =
      ψ ≫ L.m := by
    have hs' : ψ ≫ (adjointAt L.origin.actM p).hom = ψ := by
      rw [adjointAt, Iso.trans_hom, ← Category.assoc, he, hc.comp_innerIso_hom]
    rw [Category.assoc, ← restrictAt _ _ (restrictOrigin L) p, ← Category.assoc, hs']
  have hle := (range_le_endomorphismFixedSubgroup_iff _ _).mpr hs
  have hχ : R.represents.liftOfLE _ hle ≫ R.i = ψ ≫ L.m := R.represents.liftOfLE_comp _ hle
  rw [hp, ← torusCentralizer_gm_eq_dynamicCentralizer, ← hχ]
  intro S x hx
  obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  intro V b t
  let : IsCommMonObj R.Z.X := R.commutative
  rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
  change ((b ≫ a) ≫ R.i.hom.hom) * ((t ≫ (R.represents.liftOfLE _ hle).hom.hom) ≫
    R.i.hom.hom) = ((t ≫ (R.represents.liftOfLE _ hle).hom.hom) ≫ R.i.hom.hom) *
      ((b ≫ a) ≫ R.i.hom.hom)
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]

private theorem commonCentralizer (hb : FiniteGeometricOuterOrder L.origin.actM)
    (p : rationalPoints L.M) (hs : TwistedSemisimple L.origin.actM p)
    (R : RegularModel α (rationalPoints.map L.m p * L.origin.z)) :
    sameNeutralCentralizer L p := by
  have : Mono L.m.hom.hom :=
    (L.levi.isClosedSubgroup.comp L.parabolic.isClosedSubgroup).mono_overHom
  have rep : (SubgroupFunctor.range L.m).IsRepresentedBy L.m := ⟨inferInstance, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a ≫ L.m = R.i := ⟨_, rep.liftOfLE_comp _ (centralizer_le L hb p R)⟩
  have hmono : Mono (a.hom.hom ≫ L.m.hom.hom) := by
    rw [← Grp.comp_hom_hom, ha]
    exact R.represents.1
  have hr : (endomorphismFixedSubgroup (adjointAt L.origin.actM p).hom).IsRepresentedBy a := by
    refine ⟨mono_of_mono a.hom.hom L.m.hom.hom, SubgroupFunctor.ext fun T => Subgroup.ext fun x => ?_⟩
    have hx : x ≫ L.m.hom.hom ∈ (SubgroupFunctor.range R.i).carrier T ↔
        x ∈ (endomorphismFixedSubgroup (adjointAt L.origin.actM p).hom).carrier T := by
      rw [R.represents.2, mem_endomorphismFixedSubgroup, mem_endomorphismFixedSubgroup,
        Category.assoc, ← Grp.comp_hom_hom, ← restrictAt _ _ (restrictOrigin L) p, Grp.comp_hom_hom,
        ← Category.assoc, cancel_mono]
    rw [← hx, ← ha, SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
    apply exists_congr
    intro y
    rw [Grp.comp_hom_hom, ← Category.assoc, cancel_mono]
  refine ⟨{ semisimple := hs, Z := R.Z, i := a, represents := hr },
    R.toSemisimpleModel, Iso.refl _, ?_⟩
  change (identityComponentι R.Z ≫ a) ≫ L.m = 𝟙 _ ≫ identityComponentι R.Z ≫ R.i
  rw [Category.assoc, ha, Category.id_comp]

private theorem inclusion_conj (x p : rationalPoints L.M) :
    rationalPoints.map L.m ((rationalTwist L.origin.actM).conj x p) * L.origin.z =
      (rationalTwist α).conj (rationalPoints.map L.m x)
        (rationalPoints.map L.m p * L.origin.z) := by
  let i := rationalPoints.map L.m
  have ht : i (rationalPoints.map L.origin.actM.hom x) =
      L.origin.z * rationalPoints.map α.hom (i x) * L.origin.z⁻¹ := by
    dsimp only [i]
    rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      restrictOrigin, Grp.comp_hom_hom, ← Category.assoc, adjointAt, Iso.trans_hom,
      Grp.comp_hom_hom α.hom (G.innerIso L.origin.z).hom, ← Category.assoc, comp_innerIso_hom,
      constantPoint_self]
    rfl
  change i (x⁻¹ * p * rationalPoints.map L.origin.actM.hom x) * L.origin.z =
    (i x)⁻¹ * (i p * L.origin.z) * rationalPoints.map α.hom (i x)
  rw [map_mul, map_mul, map_inv, ht, mul_assoc, inv_mul_cancel_right]
  simp only [mul_assoc]

theorem realEquisingular_of_ambientRegular (hb : FiniteGeometricOuterOrder L.origin.actM)
    (p : Regular L.origin.actM) (hp : p ∈ realAmbientRegular L) : realEquisingular L p.val := by
  obtain ⟨m⟩ := p.property
  obtain ⟨g⟩ := hp
  refine ⟨m.semisimple, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨m'⟩ := regularModel_conj m x
  have hg := regularModel_conj g (rationalPoints.map L.m x)
  rw [← inclusion_conj] at hg
  exact commonCentralizer L hb _ m'.semisimple hg.some

end Langlands.Stabilization.Local.WeightedReal

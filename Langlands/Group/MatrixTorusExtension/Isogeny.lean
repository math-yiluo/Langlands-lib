import Langlands.GroupScheme.Reductive.RootDatumExistenceIndependent
import Langlands.GroupScheme.Reductive.SplitCentralIsogenyExistenceProof
import Langlands.GroupScheme.Reductive.RootDatumCorootComparison
import Langlands.GroupScheme.Torus.WeylImageFinite

/-! # Central isogenies from a finite-index map of weights -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Group.MatrixTorusExtension

section Weights
variable {J K M N U V : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup U] [AddCommGroup V]

theorem finiteOrder_of_intertwine {F : M →ₗ[ℤ] U} (hF : Function.Injective F)
    {s : M ≃ₗ[ℤ] M} {t : U ≃ₗ[ℤ] U} (h : ∀ x, F (s x) = t (F x))
    (ht : IsOfFinOrder t) : IsOfFinOrder s := by
  have hp (n : ℕ) (x) : F ((s ^ n) x) = (t ^ n) (F x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',pow_succ' t,LinearEquiv.mul_apply,LinearEquiv.mul_apply,h,ih]
  obtain ⟨n,hn,he⟩ := ht.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,LinearEquiv.ext fun x => hF ?_⟩
  rw [hp,he]; rfl

/-- A finite-index injection on weights determines the transpose on coweights. If the
reflections lift into the same finite group as the other reflections, the transpose
identifies the corresponding coroots. -/
theorem rootHom (P : RootDatum J M N) (Q : RootDatum K U V) (F : M →ₗ[ℤ] U)
    (hinj : Function.Injective F) (hfull : ∃ d : ℤ, d ≠ 0 ∧ ∀ x, ∃ y, F y = d • x)
    (hr : Set.BijOn F (Set.range P.root) (Set.range Q.root))
    (W : Subgroup (U ≃ₗ[ℤ] U)) [Finite W] (hQ : ∀ b, Q.reflection b ∈ W)
    (hlift : ∀ a, ∃ w ∈ W, ∀ x, F (P.reflection a x) = w (F x)) :
    ∃ f : RootPairing.Hom P Q, f.weightMap = F ∧ Function.Injective f.coweightMap := by
  let e : J ≃ K := (Equiv.ofInjective P.root P.root.injective).trans
    ((Set.BijOn.equiv _ hr).trans (Equiv.ofInjective Q.root Q.root.injective).symm)
  have he (a) : F (P.root a) = Q.root (e a) :=
    (Equiv.apply_ofInjective_symm Q.root.injective ⟨F (P.root a),hr.mapsTo ⟨a,rfl⟩⟩).symm
  let D := P.flip.toPerfPair.symm.toLinearMap.comp (F.dualMap.comp Q.flip.toPerfPair.toLinearMap)
  have hD (ν) : P.flip.toPerfPair (D ν) = F.dualMap (Q.flip.toPerfPair ν) :=
    P.flip.toPerfPair.apply_symm_apply _
  have hDin : Function.Injective D := by
    obtain ⟨d,hd,hs⟩ := hfull
    intro v u h
    apply Q.flip.toPerfPair.injective
    ext x
    obtain ⟨y,hy⟩ := hs x
    have hz := LinearMap.congr_fun ((hD v).symm.trans ((congrArg P.flip.toPerfPair h).trans (hD u))) y
    change Q.flip.toPerfPair v (F y) = Q.flip.toPerfPair u (F y) at hz
    rw [hy,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hz
    exact mul_left_cancel₀ hd hz
  refine ⟨⟨F,D,e,LinearMap.ext fun ν => (hD ν).symm,funext he,?_⟩,rfl,hDin⟩
  funext b
  obtain ⟨a,rfl⟩ := e.surjective b
  change D (Q.coroot (e a)) = P.coroot (e.symm (e a))
  rw [e.symm_apply_apply]
  apply P.flip.toPerfPair.injective
  rw [hD]
  let g := F.dualMap (Q.flip.toPerfPair (Q.coroot (e a)))
  have hg : g (P.root a) = 2 := by
    change Q.flip.toPerfPair (Q.coroot (e a)) (F (P.root a)) = 2
    rw [he]
    exact Q.root_coroot_two _
  let s := Module.reflection (x := P.root a) (f := g) hg
  have hs (x) : F (s x) = Q.reflection (e a) (F x) := by
    unfold s
    rw [Module.reflection_apply,map_sub,map_smul,he]
    rfl
  obtain ⟨w,hw,hw'⟩ := hlift a
  have ht : IsOfFinOrder (Q.reflection (e a) * w) :=
    W.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨_,W.mul_mem (hQ (e a)) hw⟩ : W))
  have hst : IsOfFinOrder (s * P.reflection a) :=
    finiteOrder_of_intertwine hinj (fun x => by rw [LinearEquiv.mul_apply,hs,hw']; rfl) ht
  exact Langlands.LinearAlgebra.eq_functional_of_finiteOrder_reflections (P.root a) g
    (P.flip.toPerfPair (P.coroot a)) s (P.reflection a) hg (P.root_coroot_two a)
    (fun _ => rfl) (fun _ => rfl) hst

end Weights

local notation "CBase" => Spec (CommRingCat.of ℂ)
variable {G G' : GroupScheme CBase} {T T' : CommGroupScheme CBase}

theorem reflection_mem {i : T.toGrp ⟶ G} [IsAffineHom G.X.hom] [Mono i.hom.hom.left]
    {J : Type} {P : RootDatum J (characterLattice T) (cocharacterLattice T)}
    (hP : IsRootDatumOf i P) (a : J) : P.reflection a ∈ weylImage i := by
  obtain ⟨n,σ,hn,hσ⟩ := hP.2.2 a
  let u : normalizerPoints i := ⟨n,σ,hn⟩
  refine ⟨u,LinearEquiv.ext fun x => ?_⟩
  rw [weylAction_eq i (n := u) hn x,← hσ]
  rfl

theorem centralIsogenyOfWeights (hG : IsConnectedReductive G) (hG' : IsConnectedReductive G')
    (hT : IsSplitTorus T.toGrp) (hT' : IsSplitTorus T'.toGrp)
    (i : T.toGrp ⟶ G) (i' : T'.toGrp ⟶ G') (hi : IsMaximalTorus i) (hi' : IsMaximalTorus i')
    (F : characterLattice T' →ₗ[ℤ] characterLattice T) (hinj : Function.Injective F)
    (hfull : ∃ d : ℤ, d ≠ 0 ∧ ∀ x, ∃ y, F y = d • x)
    (hr : haveI := hG.isAffineHom
          haveI := hG'.isAffineHom
          Set.BijOn F (GroupScheme.roots i') (GroupScheme.roots i))
    (hlift : haveI : IsClosedImmersion i.hom.hom.left := hi.2.1
             haveI : IsClosedImmersion i'.hom.hom.left := hi'.2.1
             ∀ u : normalizerPoints i', ∃ v : normalizerPoints i, ∀ x,
               F (weylAction i' u x) = weylAction i v (F x)) :
    ∃ (φ : G ⟶ G') (t : T ⟶ T'), i ≫ φ = CommGroupScheme.groupHom t ≫ i' ∧
      (∀ x : characterLattice T', F x = t ≫ x) ∧ IsCentralIsogeny φ := by
  have := hG.isAffineHom
  have := hG'.isAffineHom
  have := hG.smooth
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  have : IsClosedImmersion i'.hom.hom.left := hi'.2.1
  obtain ⟨K,_,Q,hQ,_⟩ := rootDatumExistenceIndependent ℂ G hG T hT i hi
  obtain ⟨J,_,P,hP,_⟩ := rootDatumExistenceIndependent ℂ G' hG' T' hT' i' hi'
  have := splitTorusWeylImageFinite ℂ G T hT i hi.2.1
  rw [← hP.2.1,← hQ.2.1] at hr
  have hl (a) : ∃ w ∈ weylImage i, ∀ x, F (P.reflection a x) = w (F x) := by
    obtain ⟨u,hu⟩ := reflection_mem hP a
    obtain ⟨v,hv⟩ := hlift u
    rw [← hu]
    exact ⟨_,⟨v,rfl⟩,hv⟩
  obtain ⟨f,hf,hc⟩ := rootHom P Q F hinj hfull hr (weylImage i) (reflection_mem hQ) hl
  rw [← hf]
  exact splitCentralIsogenyExistence ℂ G G' hG hG' T T' hT hT' i i' hi hi' K J Q P hQ hP f
    (hf.symm ▸ hinj) hc

end Langlands.Group.MatrixTorusExtension

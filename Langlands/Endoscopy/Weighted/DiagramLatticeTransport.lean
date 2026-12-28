import Langlands.Endoscopy.Weighted.DiagramSimplePeriods

/-! # Maps of the two absolute tori from integral root data -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.AbsoluteTorus
open Principal Multiplicative
open scoped Classical
set_option maxHeartbeats 1400000

variable {I X Y I' X' Y' : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y'] {Q : RootDatum I X Y} {Q' : RootDatum I' X' Y'}

/-- The character lattice of the adjoint torus is pulled back and the
cocharacter lattice of the simply connected torus is pushed forward. -/
structure LatticeMap (Q : RootDatum I X Y) (Q' : RootDatum I' X' Y') where
  idx : I ≃ I'
  root : Q'.rootSpan ℤ →ₗ[ℤ] Q.rootSpan ℤ
  co : Q.flip.rootSpan ℤ →ₗ[ℤ] Q'.flip.rootSpan ℤ
  onRoot : ∀ j, root (Q'.rootSpanMem ℤ j) = Q.rootSpanMem ℤ (idx.symm j)
  onCo : ∀ j, co (Q.flip.rootSpanMem ℤ j) = Q'.flip.rootSpanMem ℤ (idx j)
  pair : ∀ i j, Q'.pairing (idx i) (idx j) = Q.pairing i j

namespace LatticeMap

private def spanMap {ι ι' M M' : Type} [AddCommGroup M] [AddCommGroup M']
    (r : ι → M) (s : ι' → M') (e : ι → ι') (f : M →ₗ[ℤ] M') (hf : ∀ i, f (r i) = s (e i)) :
    Submodule.span ℤ (Set.range r) →ₗ[ℤ] Submodule.span ℤ (Set.range s) :=
  (f.comp (Submodule.span ℤ (Set.range r)).subtype).codRestrict _ fun x => by
    change f x.val ∈ _
    refine Submodule.span_induction (p := fun v _ => f v ∈ Submodule.span ℤ (Set.range s))
      ?_ (by simp) ?_ ?_ x.property
    · rintro _ ⟨i,rfl⟩
      rw [hf]
      exact Submodule.subset_span ⟨_,rfl⟩
    · intro a b _ _ ha hb
      rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro a b _ hb
      rw [map_smul]; exact Submodule.smul_mem _ a hb

/-- Restriction of a morphism of root pairings to the two integral spans. -/
def ofHom (f : RootPairing.Hom Q' Q) : LatticeMap Q Q' where
  idx := f.indexEquiv.symm
  root := spanMap Q'.root Q.root f.indexEquiv f.weightMap (fun i => f.root_weightMap_apply _ _ i)
  co := spanMap Q.coroot Q'.coroot f.indexEquiv.symm f.coweightMap
    (fun i => f.coroot_coweightMap_apply _ _ i)
  onRoot i := Subtype.ext (f.root_weightMap_apply _ _ i)
  onCo i := Subtype.ext (f.coroot_coweightMap_apply _ _ i)
  pair i j := by
    rw [← f.pairing,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

variable (l : LatticeMap Q Q')

def dual : LatticeMap Q'.flip Q.flip where
  idx := l.idx.symm
  root := l.co
  co := l.root
  onRoot := l.onCo
  onCo := l.onRoot
  pair i j := by
    change Q.pairing (l.idx.symm j) (l.idx.symm i) = Q'.pairing j i
    rw [← l.pair,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

variable {Γ A B A' B' : Type*} [Group Γ] [CommGroup A] [CommGroup B] [CommGroup A'] [CommGroup B']
  {Z : TorusComplex Γ A B} {Z' : TorusComplex Γ A' B'} {K : Type} [CommGroup K]
  (U : AbsoluteTorus Q Z K) (V : AbsoluteTorus Q' Z' K)

/-- Transport on adjoint points by composition on the character lattice. -/
def adjoint : B →* B' :=
  MonoidHom.mk' (fun v => V.ad.symm ((U.ad v).comp (AddMonoidHom.toMultiplicative l.root.toAddMonoidHom)))
    (by intro x y; rw [← map_mul,map_mul U.ad]; rfl)

theorem adjoint_root (j : I') (v : B) :
    V.root j (l.adjoint U V v) = U.root (l.idx.symm j) v := by
  change V.ad (V.ad.symm _) (ofAdd (Q'.rootSpanMem ℤ j)) = _
  rw [MulEquiv.apply_symm_apply]
  change U.ad v (ofAdd (l.root (Q'.rootSpanMem ℤ j))) = _
  rw [l.onRoot]; rfl

variable {U} {b : Q.flip.Base} (d : U.Weights b)

/-- Use the simple coordinates on the source to map the simply connected torus. -/
def simplyConnected : A →* A' :=
  ∏ j : b.support, (V.coroot (l.idx j.val)).comp (d.weight j)

theorem simple (j : b.support) (t : K) :
    l.simplyConnected V d (U.coroot j.val t) = V.coroot (l.idx j.val) t := by
  rw [simplyConnected,MonoidHom.finsetProd_apply,Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [MonoidHom.comp_apply,d.pair,ite_eq_left rfl]
  · intro k _ hk
    rw [MonoidHom.comp_apply,d.pair,ite_eq_right (Ne.symm hk),map_one]

theorem simplyConnected_eval (y : Q.flip.rootSpan ℤ) (t : K) :
    l.simplyConnected V d (U.eval y t) = V.eval (l.co y) t := by
  have hy : y ∈ Submodule.span ℤ (Q.flip.rootSpanMem ℤ '' b.support) := by
    rw [b.spanIntRootSupport]; trivial
  refine Submodule.span_induction
    (p := fun v _ => l.simplyConnected V d (U.eval v t) = V.eval (l.co v) t) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨i,hi,rfl⟩
    rw [l.onCo]
    exact l.simple V d ⟨i,hi⟩ t
  · rw [map_zero]
    change l.simplyConnected V d (((U.co t).toAdd 0).toMul) = ((V.co t).toAdd 0).toMul
    simp
  · intro x y _ _ hx hy
    rw [map_add,eval_add,eval_add,map_mul,hx,hy]
  · intro n u _ hu
    rw [map_smul]
    change l.simplyConnected V d (((U.co t).toAdd (n • u)).toMul) = ((V.co t).toAdd (n • l.co u)).toMul
    rw [map_zsmul (U.co t).toAdd,map_zsmul (V.co t).toAdd,toMul_zsmul,toMul_zsmul,map_zpow]
    exact congrArg (· ^ n) hu

theorem simplyConnected_coroot (j : I) (t : K) :
    l.simplyConnected V d (U.coroot j t) = V.coroot (l.idx j) t := by
  rw [coroot,l.simplyConnected_eval,l.onCo]; rfl

end LatticeMap
end Langlands.Endoscopy.Weighted.WeylCup.AbsoluteTorus

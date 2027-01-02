import Langlands.Representation.CuspidalInduction.LocalCenter.Action
import Langlands.Representation.CuspidalInduction.MoveSimple

/-! Transport of selections, incidence and their action. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open CategoryTheory Langlands Langlands.SmoothRep Langlands.Parahoric.Coefficients
open Langlands.Compact
universe uk u
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  {H J H' J' : Subgroup G} {g : G} {c : MovesGroup g H J}
  {M : S κ H} {N : S κ J} {a : M ≃ₗ[κ] N} {e : Sel κ H} {f : Sel κ J}

def Sel.Invariant (e : Sel κ H) (J : Subgroup G) : Prop :=
  ∀ g ∈ J, ∃ c : MovesGroup g H H, Sel.Moves c e e

def conjHom (c : MovesGroup g H J) : H →* J where
  toFun i := ⟨_,(c _).mp i.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' i j := Subtype.ext (by simp [mul_assoc])

omit [TopologicalSpace G] in
theorem conjHom_inv (c : MovesGroup g H J) (i : H) :
    conjHom c.inv (conjHom c i) = i := by
  apply Subtype.ext
  change g⁻¹ * (g * i.val * g⁻¹) * g⁻¹⁻¹ = i.val
  simp [mul_assoc]

theorem Conj.rev (h : Conj c M N a) (j : J) (x : M) :
    a (M.representation (conjHom c.inv j) x) = N.representation j (a x) := by
  have eq : conjHom c (conjHom c.inv j) = j := by
    apply Subtype.ext
    change g * (g⁻¹ * j.val * g⁻¹⁻¹) * g⁻¹ = j.val
    simp [mul_assoc]
  exact (h _ x).trans (by change N.representation (conjHom c _) _ = _; rw [eq])

theorem Conj.symm (h : Conj c M N a) : Conj c.inv N M a.symm := by
  intro j x
  apply a.injective
  rw [LinearEquiv.apply_symm_apply]
  exact ((h.rev j _).trans (by rw [LinearEquiv.apply_symm_apply])).symm

theorem Conj.simple (h : Conj c M N a) (i : M.IsIrreducible) : N.IsIrreducible := by
  have d : Carries M.representation N.representation a :=
    ⟨fun k => ⟨_,h k⟩,fun k => ⟨_,h.rev k⟩⟩
  exact (OrderIso.isSimpleOrder_iff d.subIso).mp i

theorem Sel.Moves.symm (m : Moves c e f) : Moves c.inv f e := by
  intro N M a h
  have t := h.symm
  simp only [inv_inv] at t
  exact (m t).symm

theorem Conj.restr {d : MovesGroup g H' J'} (t : Conj c M N a) (i : H' ≤ H) (j : J' ≤ J) :
    Conj d (restr i M) (restr j N) a := fun k => t (Subgroup.inclusion i k)

variable [IsTopologicalGroup G]

def shift (c : MovesGroup g H J) (M : S κ H) : S κ J :=
  SmoothRep.of (M.representation.comp (conjHom c.inv))
    (isSmooth_comp _ (Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _) M.isSmooth)

theorem shift_conj (c : MovesGroup g H J) (M : S κ H) :
    Conj c M (shift c M) (LinearEquiv.refl κ M) := by
  intro i x
  change M.representation i x = M.representation (conjHom c.inv (conjHom c i)) x
  rw [conjHom_inv]

def Conj.arrow (t : Conj c M N a) {T : S κ H} (i : T ⟶ M) : shift c T ⟶ N :=
  ofHom {
    toLinearMap := a.toLinearMap.comp (hom i).toLinearMap
    isIntertwining' j := by
      refine LinearMap.ext fun x => ?_
      change a (hom i (T.representation (conjHom c.inv j) x)) = N.representation j (a (hom i x))
      rw [(hom i).isIntertwining _ _ _ x,t.rev] }

theorem Conj.appears (t : Conj c M N a) {T : S κ H} (p : Appears T M) :
    Appears (shift c T) N := by
  obtain ⟨i,x,nz⟩ := p
  exact ⟨t.arrow i,x,(map_ne_zero_iff a a.injective).mpr nz⟩

theorem Sel.Moves.up_imp {d : MovesGroup g H' J'} {p : Sel κ H'} {q : Sel κ J'}
    (m : Moves d p q) (i : H' ≤ H) (j : J' ≤ J) (t : Conj c M N a) (hp : (p.up i).keep M) :
    (q.up j).keep N := by
  obtain ⟨irr,T,k,ap⟩ := hp
  exact ⟨t.simple irr,shift d T,(m (shift_conj d T)).mp k,(t.restr i j).appears ap⟩

theorem Sel.Moves.up {d : MovesGroup g H' J'} {p : Sel κ H'} {q : Sel κ J'}
    (m : Moves d p q) (i : H' ≤ H) (j : J' ≤ J) : Moves c (p.up i) (q.up j) :=
  fun t => ⟨m.up_imp i j t,Moves.up_imp (Moves.symm m) j i t.symm⟩

theorem Sel.Moves.act [CompactSpace H] [CompactSpace J] (m : Moves c e f)
    (uH : InvertibleProOrder κ H) (uJ : InvertibleProOrder κ J) (t : Conj c M N a) (x : M) :
    a (e.act uH M x) = f.act uJ N (a x) := by
  suffices h : a.toLinearMap.comp (e.act uH M) = (f.act uJ N).comp a.toLinearMap from
    LinearMap.congr_fun h x
  apply Components.ext M uH
  intro T ir i y
  change a (e.act uH M (hom i y)) = f.act uJ N (hom (t.arrow i) y)
  have b := shift_conj c T
  by_cases k : e.keep T
  · rw [e.act_of_keep uH k]
    exact (f.act_of_keep uJ ((m b).mp k) (t.arrow i) y).symm
  rw [e.act_of_not_keep uH ir k,map_zero]
  exact (f.act_of_not_keep uJ (b.simple ir) (mt (m b).mpr k) (t.arrow i) y).symm

end CuspidalInduction.LocalCenter

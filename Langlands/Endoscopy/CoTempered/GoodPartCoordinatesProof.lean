import Langlands.Endoscopy.CoTempered.GoodPartCoordinates
import Langlands.Endoscopy.CoTempered.GoodPartProof
import Langlands.Endoscopy.Parameter.TemperedSpecialization

/-! # Keeping the Weil coordinates and constructing the residual parameters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u g r i o t v k
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y : Key K} {p : B.Presentation x}
    {q : B.Presentation y} {D : StarData.{u,g,r,i,o}} {F : StarFactors.{u}}
    {base : V ≃ₜ* localWeilGroup F.F}

private theorem change_index {G H : Index (Quadratic V)} (h : G.extension = H.extension)
    (c : StarCoordinates F G base) : Nonempty (StarCoordinates F H base) := by
  cases G <;> cases H <;> simp only [Index.extension, Option.some.injEq,
    reduceCtorEq] at h
  all_goals try exact ⟨⟨c.move, c.agrees⟩⟩
  cases h
  exact ⟨⟨c.move,c.agrees⟩⟩

private def move_A {U : Type u} [Group U] [TopologicalSpace U] {n : ℕ}
    (e : V ≃ₜ* U) (ψ : ARep nonarchimedean V n) : ARep nonarchimedean U n := by
  let ι : ASource nonarchimedean U →* ASource nonarchimedean V :=
    { toFun := fun z => ((e.symm z.1.1,z.1.2),z.2)
      map_one' := by change ((e.symm 1,1),1) = ((1,1),1); rw [map_one]
      map_mul' := by
        intro x y
        change ((e.symm (x.1.1 * y.1.1), x.1.2 * y.1.2),x.2 * y.2) =
          ((e.symm x.1.1 * e.symm y.1.1,x.1.2 * y.1.2),x.2 * y.2)
        rw [map_mul] }
  refine ⟨ψ.val.comp ι, ⟨fun w => ψ.property.1.1 (e.symm w),
    ψ.property.1.2.1.comp e.symm.continuous, ?_⟩, ?_⟩
  · intro i j
    obtain ⟨p,hp⟩ := ψ.property.1.2.2 i j
    refine ⟨p,fun d a => ?_⟩
    change (ψ.val ((e.symm 1,d),a)).val i j = _
    rw [map_one]
    exact hp d a
  · change IsCompact (closure (Set.range (aWeil ψ.val ∘ e.symm)))
    rw [e.symm.surjective.range_comp]
    exact ψ.property.2

private theorem move_A_apply {U : Type u} [Group U] [TopologicalSpace U] {n : ℕ}
    (e : V ≃ₜ* U) (ψ : ARep nonarchimedean V n) (w : V) (d a : SL₂) :
    (move_A e ψ).val ((e w,d),a) = ψ.val ((w,d),a) := by
  change ψ.val ((e.symm (e w),d),a) = _
  rw [e.symm_apply_apply]

private theorem residual_parameter (z : Key K) (hz : z.G.Tempered z.ψ)
    (c : StarCoordinates F z.G base) :
    ∃ φ : LRep nonarchimedean (weilSubgroup F.F F.E) z.G.degree,
      ∃ ψ, aClassOf ψ = z.ψ.val ∧ ∀ w d a,
        Matrix.trace (ψ.val ((w,d),a)).val = Matrix.trace (φ.val (c.move w,d)).val := by
  obtain ⟨ψ,hψ,ht⟩ := hz
  let μ := move_A c.move ψ
  refine ⟨⟨restrictHom μ.val, μ.property.1.1, μ.property.1.2.1,
    μ.property.1.2.2.restrictHom⟩,ψ,hψ,?_⟩
  intro w d a
  change _ = Matrix.trace ((move_A c.move ψ).val ((c.move w,d),1)).val
  rw [move_A_apply]
  have he : ((w,d),a) = ((w,d),(1 : SL₂)) * (1,a) := by simp
  rw [he,map_mul,ht a,mul_one]

private theorem move_ground {G H : Index (Quadratic V)} (c : StarCoordinates F G base)
    (d : StarCoordinates F H base) (w : H.Weil) :
    ground G (c.move.symm (d.move w)) = ground H w := by
  apply base.injective
  rw [← c.agrees, ← d.agrees, c.move.apply_symm_apply]

private theorem index_dim {m n : StarMember.{g,r,i,o}} {j : Option m.J} {l : n.J} {a : ℕ}
    (hm : m = n) (he : HEq j (some l)) (h : ∀ t, j = some t → m.family.dim t = a) :
    n.family.dim l = a := by
  subst n
  exact h _ (eq_of_heq he)

private theorem choose_generator (T : StarKeyData D B p) (cat : BlockTraceCatalog B)
    (h : GoodPart p q) (j : Fin q.t) (z : Key K) (hz : Odd D.b → DeletesBad B T.τ z)
    (c : StarCoordinates D.factors z.G T.base) :
    ∃ e : Option (B.P z).I,
      (∀ l, e = some l → (B.P z).family.dim l = D.factors.h.val * D.factors.a.val) ∧
      (Odd D.b → B.C.goodType (B.P y).group (q.gl j) →
        ∃ l, e = some l ∧ ∀ w d a,
          Matrix.trace ((B.block z.G z.field_eq ((B.P z).block l)).val ((w,d),a)).val =
            Matrix.trace (D.factors.δ.val (c.move w,d)).val) ∧
      (Odd D.b → ¬ B.C.goodType (B.P y).group (q.gl j) → e = none) := by
  by_cases hh : Odd D.b ∧ B.C.goodType (B.P y).group (q.gl j)
  · have hg : B.C.goodType (B.P x).group (p.gl T.j) := by
      rw [h.ambient, h.block T.j j]
      exact hh.2
    obtain ⟨l,he,hl⟩ := T.oddGood hh.1 hg
    obtain ⟨f,hf⟩ := (hz hh.1).reindex
    obtain ⟨r,rfl⟩ := f.surjective l
    refine ⟨some r,?_,fun _ _ => ⟨r,rfl,?_⟩,fun _ hn => (hn hh.2).elim⟩
    · intro s hs
      cases hs
      change B.C.dim ((B.P z).block r) = _
      rw [← hf]
      exact index_dim (l := f r) T.residual he D.dim_eτ
    · intro w d a
      rw [← (cat T.τ z _ _).mp (hf r) _ _ (move_ground T.fieldτ c w),hl,
        T.fieldτ.move.apply_symm_apply]
  exact ⟨none,by simp,fun hb hg => (hh ⟨hb,hg⟩).elim,fun _ _ => rfl⟩

theorem goodPartCoordinates : GoodPartCoordinatesStatement.{u,g,r,i,o,t,v,k} := by
  intro V _ _ K B x y p q D T cat h z hz hdel
  let j : Fin q.t := ⟨0,by rw [h.one']; decide⟩
  obtain ⟨field⟩ := change_index (x.field_eq.trans y.field_eq.symm) T.field
  obtain ⟨field₀⟩ := change_index (x.field_eq.trans q.residual.field_eq.symm) T.field
  obtain ⟨fieldτ⟩ := change_index (x.field_eq.trans z.field_eq.symm) T.field
  obtain ⟨φτ,hφ⟩ := residual_parameter z hz fieldτ
  obtain ⟨ψ,hψ,_⟩ := q.residual.ψ.property
  obtain ⟨e,hd,hg,ho⟩ := choose_generator T cat h j z hdel fieldτ
  refine ⟨⟨j,field,field₀,fieldτ,move_A field₀.move ψ,φτ,e,?_,?_,hd,?_,
    ⟨ψ,hψ,?_⟩,hφ,hg,ho⟩⟩
  · rw [← h.block T.j j,T.ldim]
  · rw [← h.block T.j j,T.adim]
  · intro w d a
    rw [← (cat x y _ _).mp (h.block T.j j) _ _ (move_ground T.field field w),T.gl,
      T.field.move.apply_symm_apply]
  · intro w d a
    rw [move_A_apply]

end Langlands.Endoscopy.CoTempered

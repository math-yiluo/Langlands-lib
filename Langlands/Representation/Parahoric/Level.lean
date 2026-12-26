import Langlands.Representation.Parahoric.Iwahori
import Langlands.Representation.Parahoric.Product

/-! # Finite-level formulas for the parahoric functors

For an Iwahori decomposition of a topological group `G`, the images of `U`, `L`, `V`
in each discrete quotient `G ⧸ K i` form a product decomposition. When `G` is
compact, so that `G ⧸ K i` is finite, the averages, parahoric restriction and
parahoric induction of a representation trivial at level `i` are computed in
`G ⧸ K i`, with explicit normalized sums. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Parahoric

open CategoryTheory SmoothRep

universe u

/-- For an isomorphism `e`, `e.hom` undoes `e.inv` on vectors. -/
theorem hom_inv_apply {G : Type u} [Group G] [TopologicalSpace G] {N N' : S G} (e : N ≅ N')
    (x : N') : hom e.hom (hom e.inv x) = x :=
  congrArg (fun φ => hom φ x) e.inv_hom_id

/-- For an isomorphism `e`, `e.inv` undoes `e.hom` on vectors. -/
theorem inv_hom_apply {G : Type u} [Group G] [TopologicalSpace G] {N N' : S G} (e : N ≅ N')
    (x : N) : hom e.inv (hom e.hom x) = x :=
  congrArg (fun φ => hom φ x) e.hom_inv_id

/-- The action of the normalized sum `|A|⁻¹ ∑_{a ∈ A} a` of a finite subgroup `A`, the
idempotent of the group algebra attached to the trivial representation of `A`. -/
def finiteAvg {H : Type u} [Group H] [TopologicalSpace H] (N : S H) (A : Subgroup H)
    [Fintype A] : Module.End ℂ N :=
  (Fintype.card A : ℂ)⁻¹ • ∑ a : A, N.representation a.val

theorem finiteAvg_apply {H : Type u} [Group H] [TopologicalSpace H] (N : S H)
    (A : Subgroup H) [Fintype A] (x : N) :
    finiteAvg N A x = (Fintype.card A : ℂ)⁻¹ • ∑ a : A, N.representation a.val x := by
  simp only [finiteAvg, LinearMap.smul_apply, LinearMap.sum_apply]

/-- On a finite subgroup the average is the normalized sum. -/
theorem avg_eq_finiteAvg {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] (N : S H) (A : Subgroup H) [Fintype A] : avg N A = finiteAvg N A :=
  LinearMap.ext fun x => by rw [avg_finite, finiteAvg_apply]

namespace Iwahori

/-- An Iwahori decomposition is a closed product decomposition in the sense of
`Pair.IsProduct`. -/
theorem isProduct {G : Type u} [Group G] [TopologicalSpace G] (I : Iwahori G) :
    I.pair.IsProduct :=
  ⟨I.isClosed_U, I.isClosed_V, I.bijective⟩

/-- At each level `i` the images `U_i`, `L_i`, `V_i` of `U`, `L`, `V` in the discrete
quotient `G ⧸ K i` form a product decomposition: multiplication
`U_i × L_i × V_i → G ⧸ K i` is bijective. The quotient is finite when `G` is
compact, which is not assumed here. -/
theorem levelPair_isProduct {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (I : Iwahori G) (i : ℕ) : (I.levelPair i).IsProduct := by
  refine ⟨isClosed_discrete _, isClosed_discrete _, ?_, ?_⟩
  · rintro ⟨⟨_, u, hu, rfl⟩, ⟨_, l, hl, rfl⟩, ⟨_, v, hv, rfl⟩⟩
      ⟨⟨_, u', hu', rfl⟩, ⟨_, l', hl', rfl⟩, ⟨_, v', hv', rfl⟩⟩ h
    have h' : QuotientGroup.mk' (I.K i) (u * l * v) =
        QuotientGroup.mk' (I.K i) (u' * l' * v') := by
      simp only [map_mul]
      exact h
    obtain ⟨k, hk, hkeq⟩ := (QuotientGroup.mk'_eq_mk' _).mp h'
    obtain ⟨a, ha, b, hb, c, hc, habc⟩ :=
      I.exists_mul_mul i ((I.normal_K i).conj_mem k hk (l * v))
    have hcV : l⁻¹ * c * l ∈ I.V := by
      have := (Subgroup.mem_normalizer_iff.mp (inv_mem (I.normV hl)) c).mp
        (Subgroup.mem_inf.mp hc).1
      rwa [inv_inv] at this
    have hcK : l⁻¹ * c * l ∈ I.K i := by
      have := (I.normal_K i).conj_mem c (Subgroup.mem_inf.mp hc).2 l⁻¹
      rwa [inv_inv] at this
    have heq : u * a * (b * l) * (l⁻¹ * c * l * v) = u' * l' * v' := by
      rw [← hkeq]
      have hk' : k = (l * v)⁻¹ * (a * b * c) * (l * v) := by
        rw [habc]
        group
      rw [hk']
      group
    have key : ((⟨u * a, mul_mem hu (Subgroup.mem_inf.mp ha).1⟩ : I.U),
        (⟨b * l, mul_mem (Subgroup.mem_inf.mp hb).1 hl⟩ : I.L),
        (⟨l⁻¹ * c * l * v, mul_mem hcV hv⟩ : I.V)) =
        ((⟨u', hu'⟩ : I.U), (⟨l', hl'⟩ : I.L), (⟨v', hv'⟩ : I.V)) :=
      I.bijective.1 heq
    have e1 : u * a = u' := congrArg (fun p => p.1.val) key
    have e2 : b * l = l' := congrArg (fun p => p.2.1.val) key
    have e3 : l⁻¹ * c * l * v = v' := congrArg (fun p => p.2.2.val) key
    subst e1 e2 e3
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · exact (QuotientGroup.mk'_eq_mk' _).mpr ⟨a, (Subgroup.mem_inf.mp ha).2, rfl⟩
    · refine (QuotientGroup.mk'_eq_mk' _).mpr ⟨l⁻¹ * b * l, ?_, by group⟩
      have := (I.normal_K i).conj_mem b (Subgroup.mem_inf.mp hb).2 l⁻¹
      rwa [inv_inv] at this
    · refine (QuotientGroup.mk'_eq_mk' _).mpr ⟨v⁻¹ * (l⁻¹ * c * l) * v, ?_, by group⟩
      have := (I.normal_K i).conj_mem _ hcK v⁻¹
      rwa [inv_inv] at this
  · intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (I.K i) x
    obtain ⟨⟨u, l, v⟩, huv⟩ := I.bijective.2 g
    have huv' : u.val * l.val * v.val = g := huv
    refine ⟨(⟨QuotientGroup.mk' (I.K i) u.val, Subgroup.mem_map_of_mem _ u.property⟩,
      ⟨QuotientGroup.mk' (I.K i) l.val, Subgroup.mem_map_of_mem _ l.property⟩,
      ⟨QuotientGroup.mk' (I.K i) v.val, Subgroup.mem_map_of_mem _ v.property⟩), ?_⟩
    show QuotientGroup.mk' (I.K i) u.val * QuotientGroup.mk' (I.K i) l.val *
      QuotientGroup.mk' (I.K i) v.val = QuotientGroup.mk' (I.K i) g
    rw [← huv', map_mul, map_mul]

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (I : Iwahori G)

/-- On a representation trivial on `K i`, averaging over a subgroup `A` of `G` is
averaging over the image of `A` in `G ⧸ K i`. -/
theorem avg_level (i : ℕ) (N : S G) (hN : ∀ g ∈ I.K i, ∀ n : N, N.representation g n = n)
    (A : Subgroup G) (x : N) :
    avg N A x = avg (I.descendG i N hN) (A.map (QuotientGroup.mk' (I.K i))) x :=
  avg_transport N A (I.descendG i N hN) _ (QuotientGroup.mk' (I.K i)) rfl LinearMap.id
    (fun g y => (LinearMap.congr_fun (descendRep_apply (QuotientGroup.mk' (I.K i))
      (QuotientGroup.mk'_surjective _) N
      (fun a ha => hN a ((QuotientGroup.eq_one_iff a).mp ha)) g) y).symm) x

/-- On a representation trivial on `K i`, the ordered average defining parahoric
restriction is the ordered average at level `i`. -/
theorem project_level (i : ℕ) (N : S G) (hN : ∀ g ∈ I.K i, ∀ n : N, N.representation g n = n)
    (x : N) :
    (hom (I.pair.project N) x).val =
      (hom ((I.levelPair i).project (I.descendG i N hN)) x).val := by
  rw [Pair.project_val, Pair.project_val, I.avg_level i N hN, I.avg_level i N hN]
  rfl

/-- The finite group formula for parahoric restriction at level `i`: the ordered
average is `|U_i|⁻¹ ∑_u u (|V_i|⁻¹ ∑_v v x)`, the sums over the images `U_i`, `V_i`
of `U`, `V` in `G ⧸ K i` acting through the descended representation. -/
theorem project_level_finite (i : ℕ) [Fintype (I.levelPair i).U] [Fintype (I.levelPair i).V]
    (N : S G) (hN : ∀ g ∈ I.K i, ∀ n : N, N.representation g n = n) (x : N) :
    (hom (I.pair.project N) x).val =
      (Fintype.card (I.levelPair i).U : ℂ)⁻¹ • ∑ u : (I.levelPair i).U,
        (I.descendG i N hN).representation u.val ((Fintype.card (I.levelPair i).V : ℂ)⁻¹ •
          ∑ v : (I.levelPair i).V, (I.descendG i N hN).representation v.val x) :=
  (I.project_level i N hN x).trans ((I.levelPair i).project_finite (I.descendG i N hN) x)

/-- Parahoric restriction at level `i` in group algebra form: the ordered average is
`e_{U_i} e_{V_i}` acting on the descended representation. -/
theorem project_level_finiteAvg (i : ℕ) [Fintype (I.levelPair i).U]
    [Fintype (I.levelPair i).V] (N : S G)
    (hN : ∀ g ∈ I.K i, ∀ n : N, N.representation g n = n) (x : N) :
    (hom (I.pair.project N) x).val = finiteAvg (I.descendG i N hN) (I.levelPair i).U
      (finiteAvg (I.descendG i N hN) (I.levelPair i).V x) := by
  rw [I.project_level i N hN x, Pair.project_val, avg_eq_finiteAvg, avg_eq_finiteAvg]

/-- The finite group formula for the standard intertwiner on a function inflated
from level `i`: its value at `g` is `|U_i|⁻¹ ∑_u |V_i|⁻¹ ∑_v f(u v ḡ)`, where `ḡ` is
the image of `g` in `G ⧸ K i`. -/
theorem standard_level_finite (i : ℕ) [Fintype (I.levelPair i).U] [Fintype (I.levelPair i).V]
    (M' : S (I.levelL i)) (f : (functions (I.levelL i).subtype).obj M') (g : G) :
    ev I.L.subtype ((pull (I.levelHom i).qL (I.levelHom i).contL).obj M') g
        (hom (I.pair.standard.app ((pull (I.levelHom i).qL (I.levelHom i).contL).obj M'))
          (hom ((I.levelHom i).inflFun M') f)) =
      (Fintype.card (I.levelPair i).U : ℂ)⁻¹ • ∑ u : (I.levelPair i).U,
        (Fintype.card (I.levelPair i).V : ℂ)⁻¹ • ∑ v : (I.levelPair i).V,
          ev (I.levelL i).subtype M' (u.val * v.val * QuotientGroup.mk g) f :=
  (congrArg (ev I.L.subtype ((pull (I.levelHom i).qL (I.levelHom i).contL).obj M') g)
    ((I.levelHom i).standard_inflFun M' f)).trans
    (((I.levelHom i).ev_inflFun M' _ g).trans ((I.levelPair i).standard_finite M' f _))

/-- The inverse of `resOfLevel` is the identity on vectors. -/
theorem resOfLevel_inv_val (i : ℕ) (N : S G)
    (hN : ∀ g ∈ I.K i, ∀ n : N, N.representation g n = n)
    (y : (I.levelPair i).res.obj (I.descendG i N hN)) :
    (hom (I.resOfLevel i N hN).inv y).val = y.val := by
  have e1 : ((I.resLevel i).app (I.descendG i N hN)).inv =
      (I.levelHom i).resInflInv (I.descendG i N hN) := rfl
  rw [resOfLevel, Iso.trans_inv, SmoothRep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Functor.mapIso_inv, Iso.symm_inv, Pair.res_map_val, e1]
  exact Pair.Hom.resInflInv_val (I.levelHom i) (I.descendG i N hN) y

/-- `resOfLevel` is the identity on vectors. -/
theorem resOfLevel_hom_val (i : ℕ) (N : S G)
    (hN : ∀ g ∈ I.K i, ∀ n : N, N.representation g n = n) (x : I.pair.res.obj N) :
    (hom (I.resOfLevel i N hN).hom x).val = x.val := by
  have h := I.resOfLevel_inv_val i N hN (hom (I.resOfLevel i N hN).hom x)
  rw [inv_hom_apply] at h
  exact h.symm

/-- The inverse of `indOfLevel` pulls a function on `G ⧸ K i` back to `G`. -/
theorem indOfLevel_inv_ev (i : ℕ) (M : S I.L)
    (hM : ∀ l : I.L, l.val ∈ I.K i → ∀ m : M, M.representation l m = m)
    (f : (I.levelPair i).ind.obj (I.descendL i M hM)) (g : G) :
    ev I.L.subtype M g (hom (I.indOfLevel i M hM).inv f).val =
      ev (I.levelL i).subtype (I.descendL i M hM) (QuotientGroup.mk g) f.val :=
  rfl

/-- `indOfLevel` sends a function in the parahoric induction to the function on
`G ⧸ K i` through which it factors. -/
theorem indOfLevel_hom_ev (i : ℕ) (M : S I.L)
    (hM : ∀ l : I.L, l.val ∈ I.K i → ∀ m : M, M.representation l m = m)
    (F : I.pair.ind.obj M) (g : G) :
    ev (I.levelL i).subtype (I.descendL i M hM) (QuotientGroup.mk g)
        (hom (I.indOfLevel i M hM).hom F).val = ev I.L.subtype M g F.val := by
  have h := I.indOfLevel_inv_ev i M hM (hom (I.indOfLevel i M hM).hom F) g
  rw [inv_hom_apply] at h
  exact h.symm

end Iwahori
end Langlands.Parahoric

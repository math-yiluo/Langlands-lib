import Langlands.Endoscopy.CoTempered.InitialSupport

/-! # Infinitesimal constituents of the tempered residual representation -/

noncomputable section
set_option maxHeartbeats 1800000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation Weil ExactCoefficients
open Langlands.FiniteRepresentation
open scoped Classical

universe u g r i o t v k l
namespace InitialSupport

section
variable {G : Type u} [Group G] [TopologicalSpace G]

private theorem count (s : Multiset (ContinuousObjects.{u,0} G)) (b : IrreducibleBasis.{u,0} G) :
    ((s.bind weilConstituents).count b : ℤ) = (s.map coefficients).sum b := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons X s ih =>
    rw [Multiset.cons_bind,Multiset.count_add,Nat.cast_add,weilConstituents_count,ih,
      Multiset.map_cons,Multiset.sum_cons,Finsupp.add_apply]

private theorem contained (s t v : Multiset (ContinuousObjects.{u,0} G))
    (h : ∀ w : G, (s.map fun X => X.val.representation.character w).sum =
      (t.map fun X => X.val.representation.character w).sum +
      (v.map fun X => X.val.representation.character w).sum) :
    t.bind weilConstituents ≤ s.bind weilConstituents := by
  have hc : (s.map coefficients).sum = (t.map coefficients).sum + (v.map coefficients).sum := by
    apply sub_eq_zero.mp
    apply weilExactTrace_separates
    intro w
    simp only [map_sub,map_add,map_multiset_sum,Multiset.map_map,Function.comp_apply,
      weilExactTrace_coefficients,sub_eq_zero]
    exact h w
  have eq : s.bind weilConstituents = t.bind weilConstituents + v.bind weilConstituents := by
    ext b
    apply Nat.cast_injective (R := ℤ)
    rw [Multiset.count_add,Nat.cast_add,count,count,count,hc,Finsupp.add_apply]
  rw [eq]
  exact Multiset.le_add_right _ _

private theorem nonempty {n : ℕ} (hn : 0 < n) (ρ : G →* ComplexGL n)
    (h : (matrixObject ρ).IsContinuous) : matrixConstituents ρ ≠ 0 := by
  rw [matrixConstituents,dite_eq_left h]
  intro he
  have h0 : coefficients (⟨_,h⟩ : ContinuousObjects.{u,0} G) = 0 := by
    ext b
    have hc := weilConstituents_count (⟨_,h⟩ : ContinuousObjects.{u,0} G) b
    rw [he] at hc
    simpa using hc.symm
  have ht := weilExactTrace_coefficients 1 (⟨_,h⟩ : ContinuousObjects.{u,0} G)
  rw [h0,map_zero,map_zero] at ht
  have hm : Matrix.trace (ρ 1).val = 0 := by
    rw [← Matrix.trace_toLin'_eq]
    exact ht.symm
  simp [hn.ne'] at hm

variable [IsTopologicalGroup G]

private def glObject (ν : WeilNorm G) {n : ℕ} (φ : LRep nonarchimedean G n) :
    ContinuousObjects.{u,0} G :=
  ⟨matrixObject (wdWeil ν φ), by
    let V := Fin n → ℂ
    let := moduleTopology ℂ (Module.End ℂ V)
    let := IsModuleTopology.toContinuousAdd ℂ (Module.End ℂ V)
    let : IsModuleTopology ℂ (Matrix (Fin n) (Fin n) ℂ) :=
      inferInstanceAs (IsModuleTopology ℂ (Fin n → Fin n → ℂ))
    exact (IsModuleTopology.continuous_of_linearMap
      (Matrix.toLinAlgEquiv' (n := Fin n) (R := ℂ)).toLinearMap).comp (wdWeil_continuous ν φ)⟩

end

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {D : B.Duality}
    {seg : ∀ b : HalfSegment Λ, LRep nonarchimedean (weilSubgroup P.F P.E) (S.size b)}
    (M : StarFieldModels P B)

private def block (b : B.C.Block) : ContinuousObjects.{u,0} (weilSubgroup P.F P.E) :=
  ⟨_,diagonalWeil_continuous (artinNorm P.F P.E) (M.rep b)⟩

private theorem read (C : StarCuspidalTrace D P S seg) (x : Key K) (ht : x.G.Tempered x.ψ)
    (j : (B.packet x).Occ) (hx : B.Presents x)
    (he : ∃ e : x.G.Weil ≃ₜ* ↥(weilSubgroup P.F P.E), ∀ w, (e w).val = P.base (ground x.G w))
    (w : weilSubgroup P.F P.E) :
    (((B.P x).blocks.map (block M)).map fun X => X.val.representation.character w).sum =
      C.value ⟨(B.P x).group,(B.packet x).label j⟩ w := by
  obtain ⟨e,he⟩ := he
  obtain ⟨A,ha,h⟩ := hx.1
  have em : (M.models.weil x.G x.field_eq).symm w = e.symm w := by
    apply (M.models.weil x.G x.field_eq).injective
    rw [MulEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [M.agrees x,← he,e.apply_symm_apply]
  have hw := C.tempered x ht j e he A ha (e.symm w)
  rw [e.apply_symm_apply] at hw
  dsimp only at hw
  rw [hw,h,Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro b _
  dsimp only [Function.comp_apply]
  rw [← em,M.models.trace,← Matrix.trace_toLin'_eq]
  rfl

private theorem restrict (C : StarCuspidalTrace D P S seg) (x y : Key K)
    (hx : x.G.Tempered x.ψ) (hy : y.G.Tempered y.ψ)
    (a : (B.packet x).Occ) (b : (B.packet y).Occ) (m : HalfMultisegment Λ)
    (present : ∀ z, B.Presents z)
    (coord : ∀ z : Key K, ∃ e : z.G.Weil ≃ₜ* ↥(weilSubgroup P.F P.E),
      ∀ w, (e w).val = P.base (ground z.G w))
    (h : ∀ w, C.value ⟨(B.P x).group,(B.packet x).label a⟩ w =
      C.value ⟨(B.P y).group,(B.packet y).label b⟩ w + P.increment S seg m w) :
    weights M y ≤ weights M x := by
  let gl := paired P.lift (m.map fun b => ⟨_,seg b⟩)
  have res := contained ((B.P x).blocks.map (block M)) ((B.P y).blocks.map (block M))
    (gl.map fun d => glObject (artinNorm P.F P.E) d.2) (by
      intro w
      rw [read M C x hx a (present x) (coord x),read M C y hy b (present y) (coord y),h,
        Multiset.map_map]
      congr 1
      unfold StarPlace.increment
      congr 1
      apply Multiset.map_congr rfl
      intro d _
      unfold character
      rw [← Matrix.trace_toLin'_eq]
      rfl)
  have eq (b : B.C.Block) : infinitesimalClasses (aClassOf (M.rep b)) =
      weilConstituents (block M b) := diagonalWeil_constituents _ _
  simpa only [weights,eq,Multiset.bind_map,Function.comp_def] using res

private theorem good (present : ∀ z, B.Presents z) (parity : Parity M)
    (σ : TableOcc B) (y : Key K) (hy : y.G.Tempered y.ψ)
    (hs : M.sign (B.P σ.key).group = M.sign (B.P y).group)
    (hw : weights M y ≤ weights M σ.key) : (B.P y).bad = 0 := by
  by_contra bad
  obtain ⟨c,hc⟩ := Multiset.exists_mem_of_ne_zero bad
  have hc' : c ∈ (B.P y).blocks := Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hc)))
  have hpos : 0 < B.C.dim c := Nat.mul_pos (B.C.lPos c) (B.C.arthurPos c)
  have hn : infinitesimalClasses (aClassOf (M.rep c)) ≠ 0 :=
    nonempty hpos _ (diagonalWeil_continuous (artinNorm P.F P.E) (M.rep c))
  obtain ⟨ρ,hρ⟩ := Multiset.exists_mem_of_ne_zero hn
  have hmem : ρ ∈ weights M y := Multiset.mem_bind.mpr ⟨c,hc',hρ⟩
  obtain ⟨b,hb,hbρ⟩ := Multiset.mem_bind.mp (Multiset.mem_of_le hw hmem)
  have hgood : B.C.goodType (B.P σ.key).group b := by
    simp only [ECR.Parameter.blocks,ECR.Catalog.expand,σ.good,Multiset.map_zero,zero_add,add_zero] at hb
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hb
    exact (B.P σ.key).good j
  apply ((B.P y).other c hc).1
  apply (M.good _ _).mpr
  rw [← hs]
  exact parity b c ((present _).2.mp σ.tempered b hb) ((present _).2.mp hy c hc') ρ hbρ hρ _
    ((M.good _ _).mp hgood)

/-- The empty GL increment tests goodness at another tempered label
of the same representation. -/
theorem good_of_code (C : StarCuspidalTrace D P S seg)
    (present : ∀ z, B.Presents z) (parity : Parity M)
    (coord : ∀ z : Key K, ∃ e : z.G.Weil ≃ₜ* ↥(weilSubgroup P.F P.E),
      ∀ w, (e w).val = P.base (ground z.G w))
    (σ : TableOcc B) (y : Key K) (j : (B.packet y).Occ) (hy : y.G.Tempered y.ψ)
    (eq : σ.code = ⟨(B.P y).group,(B.packet y).label j⟩) : (B.P y).bad = 0 := by
  apply good M present parity σ y hy (congrArg (fun x : TableIrr B => M.sign x.1) eq)
  apply restrict M C σ.key y σ.tempered hy σ.occ j 0 present coord
  intro w
  change C.value σ.code w = _
  rw [eq]
  simp [StarPlace.increment,paired]

/-- In a table with a degree bound, the standard Levi controls the
degree and sign of the residual representation. Coverage is needed
only up to that bound. -/
theorem supported_bounded (U : Equiv.Perm (TableIrr B)) (act : JacquetHead.Action D U)
    (C : StarCuspidalTrace D P S seg) (present : ∀ z, B.Presents z) (parity : Parity M)
    (coord : ∀ z : Key K, ∃ e : z.G.Weil ≃ₜ* ↥(weilSubgroup P.F P.E),
      ∀ w, (e w).val = P.base (ground z.G w))
    (cap : ℕ) (bound : ∀ σ : TableOcc B, σ.key.G.degree ≤ cap)
    (levi : ∀ (H K : B.C.G) m, S.Induced (B.Y.group H) (B.Y.group K) m →
      (B.index H).SameFamily (B.index K) ∧ ∃ n, (B.index H).degree = (B.index K).degree + 2 * n)
    (sign : ∀ H K, (B.index H).SameFamily (B.index K) →
      (B.index H).degree % 2 = (B.index K).degree % 2 → M.sign H = M.sign K)
    (standard : ∀ σ : TableOcc B, ∃ m, ∃ x : TableIrr B, InitialLanglands.Standard S (U.symm σ.code) m x)
    (coverage : ∀ x : TableIrr B, (B.index x.1).degree ≤ cap → (B.Y.group x.1).Tempered x.2 →
      ∃ y : Key K, y.G.Tempered y.ψ ∧ ∃ j : (B.packet y).Occ,
        x = ⟨(B.P y).group,(B.packet y).label j⟩)
    (σ : TableOcc B) : InitialLanglands.Supported S (U.symm σ.code) := by
  obtain ⟨m,x,hx⟩ := standard σ
  have hstd := hx
  obtain ⟨_,temp,L,_,q,hq,_⟩ := hx
  obtain ⟨hf,n,hd⟩ := levi _ _ _ L
  have ha : U.symm σ.code = ⟨σ.code.1,D.dual σ.code.1 σ.code.2⟩ := act _ _
  have hp : (U.symm σ.code).1 = σ.code.1 := by rw [ha]
  rw [hp] at hd hf
  have hb : (B.index σ.code.1).degree ≤ cap := by
    change (B.index (B.P σ.key).group).degree ≤ cap
    rw [B.group_eq]
    exact bound σ
  have hs := sign _ _ hf (by omega)
  obtain ⟨y,hy,j,rfl⟩ := coverage x (by omega) temp
  have hg := good M present parity σ y hy hs (by
    apply restrict M C σ.key y σ.tempered hy σ.occ j m present coord
    intro w
    have ht := C.quotient _ _ _ _ _ L q hq w
    rw [ha,C.dual] at ht
    exact ht)
  exact ⟨m,⟨y,hy,hg,j⟩,hstd⟩

end InitialSupport

theorem initialSupport : InitialSupportStatement.{u,g,r,i,o,t,v,k,l} := by
  intro V _ _ K B P Λ S M D U seg act C present coord
  have le (σ : TableOcc B) (y : Key K) (hy : y.G.Tempered y.ψ) (j : (B.packet y).Occ)
      (m : HalfMultisegment Λ)
      (std : InitialLanglands.Standard S (U.symm σ.code) m ⟨(B.P y).group,(B.packet y).label j⟩) :
      InitialSupport.weights M y ≤ InitialSupport.weights M σ.key := by
    obtain ⟨_,_,L,_,q,hq,_⟩ := std
    apply InitialSupport.restrict M C σ.key y σ.tempered hy σ.occ j m present coord
    intro w
    have h := C.quotient _ _ _ _ _ L q hq w
    rw [show U.symm σ.code = _ from act σ.code.1 σ.code.2,C.dual] at h
    exact h
  refine ⟨le,?_⟩
  intro parity standard tempered σ
  obtain ⟨m,x,hx,hs⟩ := standard σ
  obtain ⟨y,hy,j,rfl⟩ := tempered x hx.2.1
  have hg := InitialSupport.good M present parity σ y hy hs (le σ y hy j m hx)
  exact ⟨m,⟨y,hy,hg,j⟩,hx⟩

end Langlands.Endoscopy.CoTempered

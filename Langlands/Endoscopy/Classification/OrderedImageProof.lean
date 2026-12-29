import Langlands.Endoscopy.Classification.OrderedImage

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open Packet HarmonicAnalysis
universe u v w i g r o a

namespace OrderedCuts
namespace MatrixSpan
variable {I : Type g}

private abbrev Mat (I : Type g) := I → I → ℂ
private def box {X Y : Type g} (f : X → ℂ) (h : Y → ℂ) : X → Y → ℂ := fun i j => f i * h j
private def col (M : Mat I) (j : I) : I → ℂ := fun i => M i j
private def products (I : Type g) : Submodule ℂ (Mat I) :=
  Submodule.span ℂ {M | ∃ f h, M = box f h}

private theorem project (A : Submodule ℂ (I → ℂ)) :
    ∃ P : (I → ℂ) →ₗ[ℂ] (I → ℂ), (∀ x, P x ∈ A) ∧ ∀ x ∈ A, P x = x := by
  obtain ⟨P, hP⟩ := (LinearMap.id : A →ₗ[ℂ] A).exists_extend
  exact ⟨A.subtype.comp P, fun x => (P x).property,
    fun x hx => congrArg Subtype.val (LinearMap.congr_fun hP ⟨x,hx⟩)⟩

private theorem box_span (P : Submodule ℂ (Mat I)) {a b : I → I → ℂ}
    (hp : ∀ i j, box (a i) (b j) ∈ P) {f h : I → ℂ}
    (hf : f ∈ Submodule.span ℂ (Set.range a)) (hh : h ∈ Submodule.span ℂ (Set.range b)) :
    box f h ∈ P := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    induction hh using Submodule.span_induction with
    | mem y hy => obtain ⟨j,rfl⟩ := hy; exact hp i j
    | zero => convert P.zero_mem using 1; funext i j; simp [box]
    | add x y _ _ hx hy =>
      convert P.add_mem hx hy using 1
      ext; simp [box, mul_add]
    | smul c x _ hx =>
      convert P.smul_mem c hx using 1
      ext; simp [box, mul_left_comm]
  | zero => convert P.zero_mem using 1; funext i j; simp [box]
  | add x y _ _ hx hy =>
    convert P.add_mem hx hy using 1
    ext; simp [box, add_mul]
  | smul c x _ hx =>
    convert P.smul_mem c hx using 1
    ext; simp [box, mul_assoc]

private def compress {X Y : Type g} (A : (I → ℂ) →ₗ[ℂ] (X → ℂ))
    (B : (I → ℂ) →ₗ[ℂ] (Y → ℂ)) : Mat I →ₗ[ℂ] (X → Y → ℂ) where
  toFun M i j := A (fun x => B (M x) j) i
  map_add' M N := by
    funext i j
    simp only [Pi.add_apply, map_add]
    exact congrFun (A.map_add (fun x => B (M x) j) (fun x => B (N x) j)) i
  map_smul' c M := by
    funext i j
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    exact congrFun (A.map_smul c (fun x => B (M x) j)) i

private theorem compress_box {X Y : Type g} (A : (I → ℂ) →ₗ[ℂ] (X → ℂ))
    (B : (I → ℂ) →ₗ[ℂ] (Y → ℂ)) (f h : I → ℂ) :
    compress A B (box f h) = box (A f) (B h) := by
  funext i j
  have he : (fun x => B (box f h x) j) = B h j • f := by
    funext x
    change B (f x • h) j = _
    simp [mul_comm]
  change A (fun x => B (box f h x) j) i = _
  rw [he, map_smul]
  exact mul_comm _ _

private theorem rows_cols {M : Mat I} (hm : M ∈ products I)
    (P : Submodule ℂ (Mat I)) (hp : ∀ i j, box (col M i) (M j) ∈ P) : M ∈ P := by
  obtain ⟨A, ha, hA⟩ := project (Submodule.span ℂ (Set.range (col M)))
  obtain ⟨B, hb, hB⟩ := project (Submodule.span ℂ (Set.range M))
  have fix : compress A B M = M := by
    funext i j
    have eq (x : I) : B (M x) = M x := hB _ (Submodule.subset_span ⟨x,rfl⟩)
    change A (fun x => B (M x) j) i = _
    simp_rw [eq]
    exact congrFun (hA (col M j) (Submodule.subset_span ⟨j,rfl⟩)) i
  have le : products I ≤ P.comap (compress A B) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,h,rfl⟩
    change compress A B (box f h) ∈ P
    rw [compress_box]
    exact box_span P hp (ha f) (hb h)
  exact fix ▸ (show compress A B M ∈ P from le hm)

private def swap (e : Equiv.Perm I) (c : I → ℂˣ) : Mat I →ₗ[ℂ] Mat I where
  toFun M i j := (c (e.symm j) : ℂ)⁻¹ * ((c i : ℂ) * M (e.symm j) (e i))
  map_add' M N := by funext i j; simp [mul_add]
  map_smul' t M := by funext i j; simp; ring

private theorem polarization (P : Submodule ℂ (Mat I)) (a b : I → I → ℂ)
    (hp : ∀ i j, box (a i + a j) (b i + b j) ∈ P) (i j : I) :
    box (a i) (b j) + box (a j) (b i) ∈ P := by
  convert P.sub_mem (hp i j)
    (P.smul_mem ((4 : ℂ)⁻¹) (P.add_mem (hp i i) (hp j j))) using 1
  funext x y
  simp [box]
  ring

private theorem exchange {M : Mat I} (hm : M ∈ products I) (P : Submodule ℂ (Mat I))
    (e : Equiv.Perm I) (c : I → ℂˣ)
    (hs : ∀ i j, (c j : ℂ) * M i (e j) = (c i : ℂ) * M j (e i))
    (hp : ∀ i j, box ((c i : ℂ) • col M (e i) + (c j : ℂ) • col M (e j))
      (M i + M j) ∈ P) : M ∈ P := by
  let a := fun i => (c i : ℂ) • col M (e i)
  have fixed : swap e c M = M := by
    funext i j
    change (c (e.symm j) : ℂ)⁻¹ * ((c i : ℂ) * M (e.symm j) (e i)) = _
    rw [hs, Equiv.apply_symm_apply, inv_mul_cancel_left₀ (c _).ne_zero]
  let S := LinearMap.id + swap e c
  have sym (i j : I) : swap e c (box (a i) (M j)) = box (a j) (M i) := by
    funext x y
    change (c (e.symm y) : ℂ)⁻¹ * ((c x : ℂ) *
      ((c i : ℂ) * M (e.symm y) (e i) * M j (e x))) =
        (c j : ℂ) * M x (e j) * M i y
    rw [hs _ i, Equiv.apply_symm_apply, hs _ j]
    field_simp
  have hsm : M ∈ P.comap S := by
    apply rows_cols hm
    intro x j
    obtain ⟨i,rfl⟩ := e.surjective x
    have h : S (box (a i) (M j)) ∈ P := by
      change box (a i) (M j) + swap e c (box (a i) (M j)) ∈ P
      rw [sym]
      exact polarization P a M hp i j
    have he : box (a i) (M j) = (c i : ℂ) • box (col M (e i)) (M j) := by
      funext x y
      simp [box, a, mul_assoc]
    rw [he, map_smul] at h
    exact (P.smul_mem_iff (c i).ne_zero).mp h
  have hd : M + swap e c M ∈ P := hsm
  rw [fixed, ← two_smul ℂ] at hd
  exact (P.smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0)).mp hd

end MatrixSpan

open MatrixSpan

private def conn (L : LocalGroup.{g}) : Submodule ℂ (SchwartzBruhat L.X) where
  carrier := {f | ∀ x, x ∉ L.identity → f x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f h hf hh x hx
    change f x + h x = 0
    rw [hf x hx, hh x hx, add_zero]
  smul_mem' := by
    intro c f hf x hx
    change c * f x = 0
    rw [hf x hx, mul_zero]

private theorem section_of_range {V U : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (F : V →ₗ[ℂ] U) :
    ∃ T : U →ₗ[ℂ] V, ∀ y ∈ F.range, F (T y) = y := by
  obtain ⟨S, hS⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨T, hT⟩ := S.exists_extend
  refine ⟨T, fun y hy => ?_⟩
  have he : T y = S ⟨y,hy⟩ := LinearMap.congr_fun hT ⟨y,hy⟩
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hS ⟨y,hy⟩)

private theorem split_eval {L : LocalGroup.{g}} {I : Type g}
    (P : SchwartzBruhat L.X →ₗ[ℂ] (I → ℂ)) :
    ∃ A : (I → ℂ) →ₗ[ℂ] SchwartzBruhat L.X, (∀ v, A v ∈ conn L) ∧
      ∀ v ∈ (conn L).map P, P (A v) = v := by
  let F := P.domRestrict (conn L)
  obtain ⟨T, hT⟩ := section_of_range (V := conn L) (U := I → ℂ) F
  refine ⟨(conn L).subtype.comp T, fun v => (T v).property, ?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact hT _ ⟨⟨f,hf⟩,rfl⟩

private def values {X : Type g} [TopologicalSpace X] :
    SchwartzBruhat X →ₗ[ℂ] (X → ℂ) := ⟨⟨fun f => f, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private def uncurryValues {X Y : Type g} [TopologicalSpace X] [TopologicalSpace Y] :
    SchwartzBruhat (X × Y) →ₗ[ℂ] (X → Y → ℂ) where
  toFun k x y := k (x,y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : Packet.A (B.P x).I}

private abbrev plus (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (s : A (B.P x).I) :=
  B.group (D.choice x s).pos.key

private abbrev minus (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (s : A (B.P x).I) :=
  B.group (D.choice x s).neg.key

private theorem factor_of_conn {M : Multiset B.C.Block} (d : B.Side x M)
    {f : SchwartzBruhat (B.group d.key).X} (hf : f ∈ conn (B.group d.key)) :
    ∃ h : B.S.ConnectedTest d.factor.param.group, (d.atKey rfl h).val = f := by
  have aux {G H : B.C.G} (e : G = H) :
      Function.Surjective (fun f : B.S.ConnectedTest G => (e ▸ f : B.S.ConnectedTest H)) := by
    subst H
    exact Function.surjective_id
  have sur : Function.Surjective (d.atKey (y := d.key) rfl) := aux _
  obtain ⟨h, hh⟩ := sur ⟨f,hf⟩
  exact ⟨h, congrArg Subtype.val hh⟩

variable (Y : OrderedCuts D x s)

private def posEval : SchwartzBruhat (plus D x s).X →ₗ[ℂ] (Y.groupOrbits.Regular → ℂ) :=
  LinearMap.pi fun i => (plus D x s).orbital (Y.groupOrbits.pos i)

private def negEval : SchwartzBruhat (minus D x s).X →ₗ[ℂ] (Y.groupOrbits.Regular → ℂ) :=
  LinearMap.pi fun i => (minus D x s).orbital (Y.groupOrbits.neg i)

private def gridMap : ProductTest D x s →ₗ[ℂ] Y.Grid :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    Distribution.tensor ((plus D x s).orbital (Y.groupOrbits.pos i))
      ((minus D x s).orbital (Y.groupOrbits.neg j))

private theorem tensor_grid (f : SchwartzBruhat (plus D x s).X)
    (h : SchwartzBruhat (minus D x s).X) :
    Y.gridMap (f.tensor h) = box (Y.posEval f) (Y.negEval h) := by
  funext i j
  exact Distribution.tensor_apply_tensor _ _ f h

private theorem slices {k : ProductTest D x s} (hk : k ∈ connectedProducts D x s) :
    Y.gridMap k ∈ products _ ∧
      (∀ j, col (Y.gridMap k) j ∈ (conn (plus D x s)).map Y.posEval) ∧
      (∀ i, Y.gridMap k i ∈ (conn (minus D x s)).map Y.negEval) := by
  let U := (conn (plus D x s)).map Y.posEval
  let V := (conn (minus D x s)).map Y.negEval
  induction hk using Submodule.span_induction with
  | mem k hk =>
    obtain ⟨t,rfl⟩ := hk
    change Y.gridMap ((left t).tensor (right t)) ∈ products _ ∧ _
    simp only [pair, tensor_grid]
    have hp : Y.posEval (left t) ∈ U :=
      ⟨_, ((D.choice x s).pos.atKey rfl t.1).property, rfl⟩
    have hn : Y.negEval (right t) ∈ V :=
      ⟨_, ((D.choice x s).neg.atKey rfl t.2).property, rfl⟩
    refine ⟨Submodule.subset_span ⟨_,_,rfl⟩, ?_, fun i => V.smul_mem _ hn⟩
    intro j
    convert U.smul_mem (Y.negEval (right t) j) hp using 1
    funext i
    exact mul_comm _ _
  | zero =>
    rw [map_zero]
    exact ⟨Submodule.zero_mem _, fun _ => U.zero_mem, fun _ => V.zero_mem⟩
  | add k l _ _ a b =>
    rw [map_add]
    exact ⟨Submodule.add_mem _ a.1 b.1, fun j => U.add_mem (a.2.1 j) (b.2.1 j),
      fun i => V.add_mem (a.2.2 i) (b.2.2 i)⟩
  | smul c k _ a =>
    rw [map_smul]
    exact ⟨Submodule.smul_mem _ c a.1, fun j => U.smul_mem c (a.2.1 j),
      fun i => V.smul_mem c (a.2.2 i)⟩

private def pureSpace : Submodule ℂ (ProductTest D x s) :=
  Submodule.span ℂ {k | k ∈ Set.range (fun t : (D.E x s).Tests => pair t) ∧ Y.InImage k}

private theorem pure_tensor {f : SchwartzBruhat (plus D x s).X}
    {h : SchwartzBruhat (minus D x s).X}
    (hf : f ∈ conn (plus D x s)) (hh : h ∈ conn (minus D x s))
    (ha : Y.Attained fun i => Y.posEval f i * Y.negEval h i) : f.tensor h ∈ Y.pureSpace := by
  obtain ⟨u, hu⟩ := factor_of_conn (D.choice x s).pos hf
  obtain ⟨v, hv⟩ := factor_of_conn (D.choice x s).neg hh
  obtain ⟨q,hq,hq'⟩ := ha
  refine Submodule.subset_span ⟨⟨(u,v),congrArg₂ SchwartzBruhat.tensor hu hv⟩, q, hq, ?_⟩
  intro i
  rw [hq' i, LocalGroup.OrderedOrbits.target, Distribution.tensor_apply_tensor]
  rfl

private theorem attained_zero : Y.Attained (fun _ => 0) :=
  ⟨0, fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ => map_zero _⟩

private structure Sections where
  A : (Y.groupOrbits.Regular → ℂ) →ₗ[ℂ] SchwartzBruhat (plus D x s).X
  B' : (Y.groupOrbits.Regular → ℂ) →ₗ[ℂ] SchwartzBruhat (minus D x s).X
  conA : ∀ v, A v ∈ conn (plus D x s)
  conB : ∀ v, B' v ∈ conn (minus D x s)
  evalA : ∀ v ∈ (conn (plus D x s)).map Y.posEval, Y.posEval (A v) = v
  evalB : ∀ v ∈ (conn (minus D x s)).map Y.negEval, Y.negEval (B' v) = v

private abbrev functions := Y.pureSpace.map uncurryValues

namespace Sections
variable {Y} (R : Y.Sections)

private def recover := compress (values.comp R.A) (values.comp R.B')

private theorem recover_box (f h : Y.groupOrbits.Regular → ℂ) :
    R.recover (box f h) = uncurryValues ((R.A f).tensor (R.B' h)) :=
  compress_box _ _ _ _

private theorem recover_mem {f h : Y.groupOrbits.Regular → ℂ}
    (hf : f ∈ (conn (plus D x s)).map Y.posEval) (hh : h ∈ (conn (minus D x s)).map Y.negEval)
    (ha : Y.Attained fun i => f i * h i) :
    box f h ∈ Y.functions.comap R.recover := by
  rw [Submodule.mem_comap, recover_box]
  refine ⟨_, Y.pure_tensor (R.conA f) (R.conB h) ?_, rfl⟩
  rw [R.evalA _ hf, R.evalB _ hh]
  exact ha

private theorem good {k : ProductTest D x s} (hk : k ∈ connectedProducts D x s)
    (hg : Y.Rectangular (Y.grid k) ∨ Y.Exchange (Y.grid k)) :
    R.recover (Y.grid k) ∈ Y.functions := by
  obtain ⟨hm, hp, hn⟩ := Y.slices hk
  let U := (conn (plus D x s)).map Y.posEval
  change Y.grid k ∈ Y.functions.comap R.recover
  rcases hg with h|⟨e,c,hs,h⟩
  · apply rows_cols hm
    intro i j
    exact R.recover_mem (hp i) (hn j) (h j i)
  · apply exchange hm _ e c hs
    intro i j
    exact R.recover_mem
      (U.add_mem (U.smul_mem (c i : ℂ) (hp (e i))) (U.smul_mem (c j : ℂ) (hp (e j))))
      (Submodule.add_mem _ (hn i) (hn j)) (h i j)

private theorem difference {f : SchwartzBruhat (plus D x s).X}
    {h : SchwartzBruhat (minus D x s).X}
    (hf : f ∈ conn (plus D x s)) (hh : h ∈ conn (minus D x s)) :
    uncurryValues (f.tensor h) - R.recover (Y.gridMap (f.tensor h)) ∈ Y.functions := by
  rw [tensor_grid, recover_box, ← map_sub]
  let f' := R.A (Y.posEval f)
  let h' := R.B' (Y.negEval h)
  have ha : Y.posEval f' = Y.posEval f := R.evalA _ ⟨f,hf,rfl⟩
  have hb : Y.negEval h' = Y.negEval h := R.evalB _ ⟨h,hh,rfl⟩
  dsimp only [f'] at ha
  dsimp only [h'] at hb
  have hd : (f - f').tensor h ∈ Y.pureSpace := by
    apply Y.pure_tensor (Submodule.sub_mem _ hf (R.conA _)) hh
    simpa only [map_sub, ha, sub_self, Pi.zero_apply, zero_mul] using Y.attained_zero
  have he : f'.tensor (h - h') ∈ Y.pureSpace := by
    apply Y.pure_tensor (R.conA _) (Submodule.sub_mem _ hh (R.conB _))
    simpa only [map_sub, hb, sub_self, Pi.zero_apply, mul_zero] using Y.attained_zero
  refine ⟨_, Y.pureSpace.add_mem hd he, congrArg _ ?_⟩
  ext z
  change (f z.1 - f' z.1) * h z.2 + f' z.1 * (h z.2 - h' z.2) =
    f z.1 * h z.2 - f' z.1 * h' z.2
  ring

include R in
private theorem lift_grid (hg : Y.GridSpan) : Y.PureImage := by
  intro k hk hi
  have le : connectedProducts D x s ≤ Y.functions.comap
      (uncurryValues - R.recover.comp Y.gridMap) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact R.difference ((D.choice x s).pos.atKey rfl t.1).property
      ((D.choice x s).neg.atKey rfl t.2).property
  have hp : R.recover (Y.grid k) ∈ Y.functions := by
    change Y.grid k ∈ Y.functions.comap R.recover
    refine (Submodule.span_le.mpr ?_) (hg k hk hi)
    rintro _ ⟨⟨h,hh,rfl⟩,hc⟩
    exact R.good hh hc
  have hdiff : uncurryValues k - R.recover (Y.grid k) ∈ Y.functions := le hk
  have hsum := Y.functions.add_mem hdiff hp
  rw [sub_add_cancel] at hsum
  obtain ⟨t,ht,he⟩ := hsum
  have htk : t = k := by
    ext z
    exact congrFun (congrFun he z.1) z.2
  exact htk ▸ ht

end Sections

private theorem grid_of_pure {t : (D.E x s).Tests} (hi : Y.InImage (pair t)) :
    Y.Rectangular (Y.grid (pair t)) := by
  intro i j
  obtain ⟨f,hf,hm⟩ := hi
  let c := Y.grid (pair t) i j
  refine ⟨c • f, ?_, ?_⟩
  · intro ho
    constructor
    · intro hp z hz
      change c * f.val z = 0
      rw [(hf ho).1 hp z hz, mul_zero]
    · intro hn z hz
      change c * f.val z = 0
      rw [(hf ho).2 hn z hz, mul_zero]
  · intro δ
    rw [map_smul, smul_eq_mul, hm δ]
    change Y.gridMap (pair t) i j * Y.gridMap (pair t) δ δ =
      Y.gridMap (pair t) δ j * Y.gridMap (pair t) i δ
    simp only [pair, tensor_grid, box]
    ring

private theorem pure_to_grid (hp : Y.PureImage) : Y.GridSpan := by
  intro k hk hi
  change Y.gridMap k ∈ _
  rw [← Submodule.mem_comap]
  refine (Submodule.span_le.mpr ?_) (hp k hk hi)
  rintro _ ⟨⟨t,rfl⟩,ht⟩
  exact Submodule.subset_span
    ⟨⟨pair t, Submodule.subset_span ⟨t,rfl⟩, rfl⟩, Or.inl (Y.grid_of_pure ht)⟩

end OrderedCuts

open OrderedCuts

theorem orderedImage : OrderedImageStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D x s Y
  obtain ⟨A,ha,hA⟩ := split_eval (L := plus D x s) Y.posEval
  obtain ⟨N,hn,hN⟩ := split_eval (L := minus D x s) Y.negEval
  let R : Y.Sections := ⟨A,N,ha,hn,hA,hN⟩
  exact ⟨R.lift_grid, Y.pure_to_grid⟩

end Langlands.Endoscopy.Classification.PacketTable.Transfers

import Langlands.Representation.Parahoric.Functors

/-! # Parahoric functors and inflation

Parahoric restriction and induction commute with inflation along compatible
homomorphisms of averaging data (Crisp–Meir–Onn, Theorem 2.15(5)). -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Parahoric

open CategoryTheory SmoothRep

universe u

variable {G H L L' : Type u} [Group G] [Group H] [Group L] [Group L']
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace L']
  [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup H] [CompactSpace H]

/-- Averages on a pulled-back representation are averages over the image subgroup. -/
theorem avg_pull (q : G →* H) (hq : Continuous q) (N : S H) (A : Subgroup G) (x : N) :
    avg ((pull q hq).obj N) A x = avg N (A.map q) x :=
  avg_transport ((pull q hq).obj N) A N (A.map q) q rfl LinearMap.id (fun _ _ => rfl) x

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem mem_normalizer_of_normal (K : Subgroup G) [hK : K.Normal] (g : G) :
    g ∈ Subgroup.normalizer (K : Set G) :=
  Subgroup.mem_normalizer_iff.mpr fun h => ⟨fun hh => hK.conj_mem h hh g, fun hh => by
    have := hK.conj_mem _ hh g⁻¹
    simpa [mul_assoc] using this⟩

/-- Averages over a subgroup and over a normal subgroup commute. -/
theorem avg_comm_of_normal (N : S G) (V K : Subgroup G) [K.Normal] (x : N) :
    avg N V (avg N K x) = avg N K (avg N V x) := by
  rw [avg_product N V K (V ⊔ K) le_sup_left le_sup_right (fun g hg => by
      rw [← SetLike.mem_coe, Subgroup.mul_normal V K] at hg
      exact Set.mem_mul.mp hg),
    avg_product N K V (V ⊔ K) le_sup_right le_sup_left (fun g hg => by
      rw [sup_comm, ← SetLike.mem_coe, Subgroup.normal_mul K V] at hg
      exact Set.mem_mul.mp hg)]

omit [CompactSpace G] in
/-- A function in the coinduced space takes the same value at `ι l` and at `1`
when `l` acts trivially. -/
theorem ev_of_trivial {ι : L →* G} (M : S L) (l : L) (hl : ∀ m : M, M.representation l m = m)
    (f : (functions ι).obj M) : ev ι M (ι l) f = ev ι M 1 f := by
  have h := f.val.property l 1
  rw [mul_one] at h
  exact h.trans (hl _)

/-- The standard intertwiner does not see averaging over a normal subgroup `K`
whose elements are products `u ι(l) v` with `l` acting trivially. -/
theorem Pair.standard_avg {ι : L →* G} (D : Pair ι) (M : S L) (K : Subgroup G) [K.Normal]
    (hK : ∀ k ∈ K, ∃ u ∈ D.U, ∃ l : L, (∀ m : M, M.representation l m = m) ∧
      ∃ v ∈ D.V, u * ι l * v = k)
    (y : (functions ι).obj M) :
    hom (D.standard.app M) (avg ((functions ι).obj M) K y) = hom (D.standard.app M) y := by
  apply ev_ext
  intro g
  rw [D.standard_apply, D.standard_apply, ← avg_normalizer _ K (mem_normalizer_of_normal K g) y,
    avg_comm_of_normal _ D.V K]
  refine map_avg_const _ K ((ev ι M 1).comp (avg ((functions ι).obj M) D.U))
    (avg ((functions ι).obj M) D.V (((functions ι).obj M).representation g y))
    (ev ι M 1 (avg ((functions ι).obj M) D.U (avg ((functions ι).obj M) D.V
      (((functions ι).obj M).representation g y)))) fun k hk => ?_
  obtain ⟨u, hu, l, hl, v, hv, rfl⟩ := hK k hk
  change ev ι M 1 (avg ((functions ι).obj M) D.U (((functions ι).obj M).representation
    (u * ι l * v) (avg ((functions ι).obj M) D.V (((functions ι).obj M).representation g y)))) = _
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, avg_fixed _ D.V hv,
    avg_apply _ D.U hu, avg_normalizer _ D.U (D.normU l), ev_action, one_mul,
    ev_of_trivial M l hl]

namespace Pair

variable {ι : L →* G} {ι' : L' →* H}

/-- Compatible homomorphisms from one pair of averaging data to another. -/
structure Hom (D : Pair ι) (D' : Pair ι') where
  q : G →* H
  qL : L →* L'
  cont : Continuous q
  contL : Continuous qL
  comm : ∀ l, q (ι l) = ι' (qL l)
  mapU : D.U.map q = D'.U
  mapV : D.V.map q = D'.V

variable {D : Pair ι} {D' : Pair ι'}

theorem Hom.op_pull (F : D.Hom D') (N : S H) (x : N) :
    hom (D.op ((pull F.q F.cont).obj N)) x = hom (D'.op N) x := by
  have h1 := avg_pull F.q F.cont N D.V x
  have h2 := avg_pull F.q F.cont N D.U (avg N D'.V x)
  rw [F.mapV] at h1
  rw [F.mapU] at h2
  exact (congrArg (avg ((pull F.q F.cont).obj N) D.U) h1).trans h2

/-- The component of the inflation isomorphism for restriction. -/
def Hom.resInflHom (F : D.Hom D') (N : S H) :
    (pull F.q F.cont ⋙ D.res).obj N ⟶ (D'.res ⋙ pull F.qL F.contL).obj N := ofHom
  { toLinearMap := LinearMap.codRestrict (hom (D'.ordered.app N)).range.toSubmodule
      (hom (D.ordered.app ((pull F.q F.cont).obj N))).range.toSubmodule.subtype (by
        rintro ⟨_, y, rfl⟩
        exact ⟨y, (F.op_pull N y).symm⟩)
    isIntertwining' := fun l => LinearMap.ext fun x => Subtype.ext (by
      change N.representation (F.q (ι l)) x.val = N.representation (ι' (F.qL l)) x.val
      rw [F.comm]) }

/-- The inverse component. -/
def Hom.resInflInv (F : D.Hom D') (N : S H) :
    (D'.res ⋙ pull F.qL F.contL).obj N ⟶ (pull F.q F.cont ⋙ D.res).obj N := ofHom
  { toLinearMap := LinearMap.codRestrict
      (hom (D.ordered.app ((pull F.q F.cont).obj N))).range.toSubmodule
      (hom (D'.ordered.app N)).range.toSubmodule.subtype (by
        rintro ⟨_, y, rfl⟩
        exact ⟨y, F.op_pull N y⟩)
    isIntertwining' := fun l => LinearMap.ext fun x => Subtype.ext (by
      change N.representation (ι' (F.qL l)) x.val = N.representation (F.q (ι l)) x.val
      rw [F.comm]) }

/- Equalities between vectors of the two differently described subspaces are proved
through `LinearMap.codRestrict_apply`, so that the kernel never compares the two
range predicates. -/
theorem Hom.resInflHom_val (F : D.Hom D') (N : S H) (x : (pull F.q F.cont ⋙ D.res).obj N) :
    (hom (F.resInflHom N) x).val = x.val :=
  (LinearMap.codRestrict_apply _ _ x).trans (Submodule.subtype_apply x)

theorem Hom.resInflInv_val (F : D.Hom D') (N : S H) (x : (D'.res ⋙ pull F.qL F.contL).obj N) :
    (hom (F.resInflInv N) x).val = x.val :=
  (LinearMap.codRestrict_apply _ _ x).trans (Submodule.subtype_apply x)

theorem res_map_val {N N' : S G} (f : N ⟶ N') (x : D.res.obj N) :
    (hom (D.res.map f) x).val = hom f x.val := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup H] [CompactSpace H] in
theorem pull_map_apply (q : G →* H) (hq : Continuous q) {N N' : S H} (f : N ⟶ N') (x : N) :
    hom ((pull q hq).map f) x = hom f x := rfl

/-- Parahoric restriction commutes with inflation (pullback along `q` and `qL`).
The isomorphism is the identity on underlying vectors. -/
def Hom.resInfl (F : D.Hom D') :
    pull F.q F.cont ⋙ D.res ≅ D'.res ⋙ pull F.qL F.contL :=
  NatIso.ofComponents
    (fun N =>
      { hom := F.resInflHom N
        inv := F.resInflInv N
        hom_inv_id := hom_ext fun x =>
          Subtype.ext ((F.resInflInv_val N _).trans (F.resInflHom_val N x))
        inv_hom_id := hom_ext fun x =>
          Subtype.ext ((F.resInflHom_val N _).trans (F.resInflInv_val N x)) })
    (fun {N N'} f => hom_ext fun x => by
      apply Subtype.ext
      change (hom (F.resInflHom N') (hom ((pull F.q F.cont ⋙ D.res).map f) x)).val =
        (hom ((D'.res ⋙ pull F.qL F.contL).map f) (hom (F.resInflHom N) x)).val
      exact (F.resInflHom_val N' _).trans (congrArg (hom f) (F.resInflHom_val N x)).symm)

/-- Composition with `q`, from coinduced functions on `H` to coinduced functions on `G`. -/
def Hom.inflFun (F : D.Hom D') (M : S L') :
    (pull F.q F.cont).obj ((functions ι').obj M) ⟶
      (functions ι).obj ((pull F.qL F.contL).obj M) :=
  ofHom (smoothLift ((pull F.q F.cont).obj ((functions ι').obj M)).isSmooth
    { toFun := fun f => ⟨fun g => f.val.val (F.q g), by
        intro l g
        change f.val.val (F.q (ι l * g)) = M.representation (F.qL l) (f.val.val (F.q g))
        rw [map_mul, F.comm]
        exact f.val.property (F.qL l) (F.q g)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      isIntertwining' := fun g => LinearMap.ext fun f => Subtype.ext (funext fun x => by
        change f.val.val (F.q x * F.q g) = f.val.val (F.q (x * g))
        rw [map_mul]) })

omit [CompactSpace G] [CompactSpace H] in
theorem Hom.ev_inflFun (F : D.Hom D') (M : S L') (f : (functions ι').obj M) (g : G) :
    ev ι ((pull F.qL F.contL).obj M) g (hom (F.inflFun M) f) = ev ι' M (F.q g) f := rfl

omit [CompactSpace G] [CompactSpace H] in
theorem Hom.inflFun_injective (F : D.Hom D') (hq : Function.Surjective F.q) (M : S L') :
    Function.Injective (hom (F.inflFun M)) := by
  intro f f' h
  apply ev_ext
  intro x
  obtain ⟨g, rfl⟩ := hq x
  rw [← F.ev_inflFun, ← F.ev_inflFun, h]

/-- Composition with `q` intertwines the two standard intertwiners. -/
theorem Hom.standard_inflFun (F : D.Hom D') (M : S L') (f : (functions ι').obj M) :
    hom (D.standard.app ((pull F.qL F.contL).obj M)) (hom (F.inflFun M) f) =
      hom (F.inflFun M) (hom (D'.standard.app M) f) := by
  apply ev_ext
  intro g
  rw [D.standard_apply, ← (hom (F.inflFun M)).isIntertwining, ← avg_natural D.V,
    ← avg_natural D.U, F.ev_inflFun, F.ev_inflFun, D'.standard_apply, map_one]
  exact congrArg (ev ι' M 1) (F.op_pull _ _)

omit [CompactSpace G] [CompactSpace H] in
/-- A coinduced function on `G` that is invariant under the kernel of `q` comes from
a coinduced function on the discrete group `H`. -/
theorem Hom.exists_inflFun [DiscreteTopology H] (F : D.Hom D') (hq : Function.Surjective F.q)
    (hqL : Function.Surjective F.qL) (M : S L')
    (y : (functions ι).obj ((pull F.qL F.contL).obj M))
    (hy : ∀ k, F.q k = 1 →
      ((functions ι).obj ((pull F.qL F.contL).obj M)).representation k y = y) :
    ∃ f, hom (F.inflFun M) f = y := by
  have key : ∀ a b, F.q a = F.q b → y.val.val a = y.val.val b := by
    intro a b hab
    have h1 : F.q (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, hab, inv_mul_cancel]
    have h2 := congrArg (ev ι _ a) (hy _ h1)
    rw [ev_action, mul_inv_cancel_left] at h2
    exact h2.symm
  let s := Function.surjInv hq
  have hs : ∀ h, F.q (s h) = h := Function.surjInv_eq hq
  refine ⟨⟨⟨fun h => y.val.val (s h), ?_⟩, ?_⟩, ?_⟩
  · intro l' h
    obtain ⟨l, rfl⟩ := hqL l'
    change y.val.val (s (ι' (F.qL l) * h)) = M.representation (F.qL l) (y.val.val (s h))
    rw [key (s (ι' (F.qL l) * h)) (ι l * s h) (by rw [hs, map_mul, F.comm, hs])]
    exact y.val.property l (s h)
  · refine ⟨⟨⊥, isOpen_discrete _⟩, fun k => ?_⟩
    have hk : k.val = 1 := Subgroup.mem_bot.mp k.property
    have h1 : (Representation.coind ι' M.representation) k.val = 1 := by rw [hk, map_one]
    exact LinearMap.congr_fun h1 _
  · apply ev_ext
    intro g
    change y.val.val (s (F.q g)) = y.val.val g
    exact key _ _ (hs _)

omit [CompactSpace G] [CompactSpace H] in
theorem Hom.inflFun_natural (F : D.Hom D') {M M' : S L'} (f : M ⟶ M')
    (y : (functions ι').obj M) :
    hom (F.inflFun M') (hom ((functions ι').map f) y) =
      hom ((functions ι).map ((pull F.qL F.contL).map f)) (hom (F.inflFun M) y) :=
  ev_ext fun _ => rfl

/-- The component of the inflation isomorphism for induction, before inversion. -/
def Hom.indInflHom (F : D.Hom D') (M : S L') :
    (D'.ind ⋙ pull F.q F.cont).obj M ⟶ (pull F.qL F.contL ⋙ D.ind).obj M := ofHom
  { toLinearMap := LinearMap.codRestrict
      (hom (D.standard.app ((pull F.qL F.contL).obj M))).range.toSubmodule
      ((hom (F.inflFun M)).toLinearMap.comp
        (hom (D'.standard.app M)).range.toSubmodule.subtype) (by
        rintro ⟨_, y, rfl⟩
        exact ⟨hom (F.inflFun M) y, F.standard_inflFun M y⟩)
    isIntertwining' := fun g => LinearMap.ext fun x => Subtype.ext
      ((hom (F.inflFun M)).isIntertwining _ _ g x.val) }

theorem Hom.indInflHom_val (F : D.Hom D') (M : S L') (x : (D'.ind ⋙ pull F.q F.cont).obj M) :
    (hom (F.indInflHom M) x).val = hom (F.inflFun M) x.val :=
  LinearMap.codRestrict_apply _ _ x

theorem ind_map_val {M M' : S L} (f : M ⟶ M') (x : D.ind.obj M) :
    (hom (D.ind.map f) x).val = hom ((functions ι).map f) x.val := rfl

theorem Hom.indInflHom_bijective [DiscreteTopology H] (F : D.Hom D')
    (hq : Function.Surjective F.q) (hqL : Function.Surjective F.qL)
    (hK : ∀ k, F.q k = 1 → ∃ u ∈ D.U, ∃ l : L, F.qL l = 1 ∧ ∃ v ∈ D.V, u * ι l * v = k)
    (M : S L') : Function.Bijective (hom (F.indInflHom M)) := by
  constructor
  · intro x x' h
    apply Subtype.ext
    apply F.inflFun_injective hq M
    rw [← F.indInflHom_val, ← F.indInflHom_val, h]
  · intro z
    obtain ⟨y, hy⟩ := onto_surjective D.standard ((pull F.qL F.contL).obj M) z
    let Fn := (functions ι).obj ((pull F.qL F.contL).obj M)
    obtain ⟨f, hf⟩ := F.exists_inflFun hq hqL M (avg Fn F.q.ker y) fun k hk =>
      avg_fixed Fn F.q.ker (MonoidHom.mem_ker.mpr hk) y
    refine ⟨hom (onto D'.standard M) f, Subtype.ext ?_⟩
    rw [F.indInflHom_val, ← hy]
    refine (F.standard_inflFun M f).symm.trans ?_
    rw [hf]
    refine (D.standard_avg _ F.q.ker (fun k hk => ?_) y)
    obtain ⟨u, hu, l, hl, v, hv, e⟩ := hK k (MonoidHom.mem_ker.mp hk)
    refine ⟨u, hu, l, fun m => ?_, v, hv, e⟩
    change M.representation (F.qL l) m = m
    rw [hl, map_one]
    rfl

/-- Parahoric induction commutes with inflation, when `H` is discrete, `q` and `qL`
are surjective and every element of the kernel of `q` is a product `u ι(l) v` with
`u ∈ U`, `v ∈ V` and `l` in the kernel of `qL`. The isomorphism is composition with `q`. -/
def Hom.indInfl [DiscreteTopology H] (F : D.Hom D')
    (hq : Function.Surjective F.q) (hqL : Function.Surjective F.qL)
    (hK : ∀ k, F.q k = 1 → ∃ u ∈ D.U, ∃ l : L, F.qL l = 1 ∧ ∃ v ∈ D.V, u * ι l * v = k) :
    pull F.qL F.contL ⋙ D.ind ≅ D'.ind ⋙ pull F.q F.cont :=
  (NatIso.ofComponents
    (fun M => SmoothRep.mkIso ((hom (F.indInflHom M)).ofBijective
      (F.indInflHom_bijective hq hqL hK M)))
    (fun {M M'} f => hom_ext fun x => Subtype.ext <|
      (F.indInflHom_val M' _).trans ((F.inflFun_natural f x.val).trans
        (congrArg (hom ((functions ι).map ((pull F.qL F.contL).map f)))
          (F.indInflHom_val M x)).symm))).symm

end Pair
end Langlands.Parahoric

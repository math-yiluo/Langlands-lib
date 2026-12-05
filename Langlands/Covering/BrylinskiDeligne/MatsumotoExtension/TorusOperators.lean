import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.Extension

/-!
# Torus operators and the rank-one relations in Matsumoto's extension

For `z` in the torus cover `H`, the operator `λ(z)` multiplies a point of Matsumoto's set on the
left by the image of `z` and its torus coordinate by `z`. It lies in the left group `L`: some
`l ∈ L` covers the same translation, and `a⁻¹ l⁻¹ λ(z)`, for the coefficient `a ∈ A` with the
same value at the base point, fixes the base point and commutes with the transitive right
group, so it is the identity (`eq_one_of_commute_of_fixes`). The group `L` acts freely because
it commutes with the transitive right group. In `L` the operators `λ_α`, `λ(x_α(t))` and
`λ(z)` satisfy the relations of the rank-one subgroup of `α`:

* `λ_α λ(z) = λ(θ_α z) λ_α`;
* `λ_α² = λ(h̃_α(-1))`;
* `λ(z) λ(u) = λ(z̄ u z̄⁻¹) λ(z)`;
* `λ_α λ(x_α(t)) λ_α = λ(x_α(-t⁻¹)) λ(h̃_α(-t⁻¹)) λ_α λ(x_α(-t⁻¹))` for `t ≠ 0`.
-/

noncomputable section

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.GroupScheme.SplitExistence Langlands.Group RootPairing

universe u v w

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}

namespace Sset

variable {D : ChevalleyData P b} {K : Type u} [Field K] {A : Type v} [CommGroup A] [Finite J]
  [P.IsReduced] {T : TorusCover.{u, v, w} b K A} (hspan : P.corootSpan ℤ = ⊤)

variable (T) in
/-- Left multiplication by a lifted torus element. -/
def lamTFun (z : T.H) (q : Sset D T) : Sset D T :=
  ⟨(D.torusHom (T.proj z) * q.1.1, (z * q.1.2.1, q.1.2.2)),
    (D.chevSub K).mul_mem (torusSub_le_chevSub D K (ChevalleyData.torusHom_mem_torusSub _)) q.2.1,
    by
      rw [bruhatN_torus_mul D K (ChevalleyData.torusHom_mem_torusSub _) q.2.1, q.2.2]
      simp only [piX, map_mul, mul_assoc]⟩

theorem lamTFun_mul (z z' : T.H) (q : Sset D T) :
    lamTFun T (z * z') q = lamTFun T z (lamTFun T z' q) :=
  Subtype.ext (Prod.ext (by simp only [lamTFun, map_mul, mul_assoc])
    (Prod.ext (mul_assoc _ _ _) rfl))

theorem lamTFun_one (q : Sset D T) : lamTFun T 1 q = q :=
  Subtype.ext (Prod.ext (by simp [lamTFun]) (Prod.ext (one_mul _) rfl))

theorem lamTFun_incl (a : A) (q : Sset D T) : lamTFun T (T.incl a) q = a • q :=
  Subtype.ext (Prod.ext (by simp [lamTFun, T.proj_incl]; rfl) rfl)

variable (T) in
/-- `λ(z)` as a permutation. -/
def lamT (z : T.H) : Equiv.Perm (Sset D T) where
  toFun := lamTFun T z
  invFun := lamTFun T z⁻¹
  left_inv q := by rw [← lamTFun_mul, inv_mul_cancel, lamTFun_one]
  right_inv q := by rw [← lamTFun_mul, mul_inv_cancel, lamTFun_one]

theorem lamT_apply (z : T.H) (q : Sset D T) : lamT (D := D) T z q = lamTFun T z q := rfl

theorem lamT_mul (z z' : T.H) : lamT (D := D) T (z * z') = lamT T z * lamT T z' :=
  Equiv.ext fun q => lamTFun_mul z z' q

theorem lamT_incl (a : A) : lamT (D := D) T (T.incl a) = smulPerm a :=
  Equiv.ext fun q => lamTFun_incl a q

theorem base_lamTFun (z : T.H) (q : Sset D T) :
    base (lamTFun T z q) = D.torusHom (T.proj z) * base q := rfl

theorem rhoWFun_lamTFun (β : b.support) (z : T.H) (q : Sset D T) :
    rhoWFun T hspan β (lamTFun T z q) = lamTFun T z (rhoWFun T hspan β q) := by
  have ht := ChevalleyData.torusHom_mem_torusSub (D := D) (K := K) (T.proj z)
  have e1 : bruhatN D K (D.torusHom (T.proj z) * q.1.1 * D.wn β) =
      D.torusHom (T.proj z) * bruhatN D K (q.1.1 * D.wn β) := by
    rw [mul_assoc]; exact bruhatN_torus_mul D K ht (mul_wn_mem β q)
  have e2 : bruhatN D K (D.torusHom (T.proj z) * q.1.1) =
      D.torusHom (T.proj z) * bruhatN D K q.1.1 := bruhatN_torus_mul D K ht q.2.1
  apply Subtype.ext
  rcases bruhatN_mul_wn_cases D K β q.2.1 with hw | ⟨s, hs⟩
  · have hw' : bruhatN D K (D.torusHom (T.proj z) * q.1.1 * D.wn β) =
        bruhatN D K (D.torusHom (T.proj z) * q.1.1) * D.wn β := by
      rw [e1, e2, hw, mul_assoc]
    rw [rhoWFun_of_weyl hspan β (lamTFun T z q) hw']
    change _ = (D.torusHom (T.proj z) * (rhoWFun T hspan β q).1.1,
      (z * (rhoWFun T hspan β q).1.2.1, (rhoWFun T hspan β q).1.2.2))
    rw [rhoWFun_of_weyl hspan β q hw]
    exact Prod.ext (mul_assoc _ _ _) (rhoX_mul_left T β z q.1.2)
  · have hs' : bruhatN D K (D.torusHom (T.proj z) * q.1.1 * D.wn β) =
        bruhatN D K (D.torusHom (T.proj z) * q.1.1) *
          D.torusHom (ChevalleyData.corootChar (P := P) (β : J) s) := by
      rw [e1, e2, hs, mul_assoc]
    rw [rhoWFun_of_torus hspan β (lamTFun T z q) s hs']
    change _ = (D.torusHom (T.proj z) * (rhoWFun T hspan β q).1.1,
      (z * (rhoWFun T hspan β q).1.2.1, (rhoWFun T hspan β q).1.2.2))
    rw [rhoWFun_of_torus hspan β q s hs]
    exact Prod.ext (mul_assoc _ _ _) (Prod.ext (mul_assoc _ _ _) rfl)

theorem lamT_commute_rightGens (z : T.H) :
    ∀ r ∈ rightGens D T hspan, lamT T z * r = r * lamT T z := by
  rintro r ((⟨v, hv, rfl⟩ | ⟨j, rfl⟩) | ⟨c, rfl⟩) <;> ext1 q
  · exact Subtype.ext (Prod.ext (mul_assoc _ _ _).symm rfl)
  · exact (rhoWFun_lamTFun hspan j z q).symm
  · exact Subtype.ext (Prod.ext rfl (Prod.ext (by
      change z * (T.incl c * q.1.2.1) = T.incl c * (z * q.1.2.1)
      rw [← mul_assoc, ← mul_assoc, T.incl_comm]) rfl))

theorem lamT_commute_rightGroup (z : T.H) :
    ∀ r ∈ rightGroup D T hspan, lamT T z * r = r * lamT T z := by
  have h : rightGroup D T hspan ≤ Subgroup.centralizer {lamT (D := D) T z} := by
    rw [rightGroup, Subgroup.closure_le]
    intro r hr
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    rintro _ rfl
    exact lamT_commute_rightGens hspan z r hr
  intro r hr
  exact Subgroup.mem_centralizer_iff.1 (h hr) _ rfl

/-- `λ(z)` lies in the left group. -/
theorem lamT_mem_leftGroup (z : T.H) : lamT T z ∈ leftGroup D T hspan := by
  obtain ⟨l, hl, hgl⟩ := chevSub_le_leftTranslations D T hspan
    (torusSub_le_chevSub D K (ChevalleyData.torusHom_mem_torusSub (T.proj z)))
  set e := l⁻¹ * lamT T z with he
  have hb : base (e (basePoint D T)) = base (basePoint D T) := by
    have h1 := hgl (l⁻¹ (basePoint D T))
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h1
    rw [he, Equiv.Perm.coe_mul, Function.comp_apply, lamT_apply, Equiv.Perm.coe_inv]
    have h2 := hgl (l.symm (lamTFun T z (basePoint D T)))
    rw [Equiv.apply_symm_apply, base_lamTFun] at h2
    exact mul_left_cancel h2.symm
  obtain ⟨a, ha⟩ := fibreData.exists_smul (basePoint D T) (e (basePoint D T)) hb.symm
  have hcomm : ∀ r ∈ rightGroup D T hspan,
      ((smulPerm a)⁻¹ * e) * r = r * ((smulPerm a)⁻¹ * e) := by
    intro r hr
    have h1 := left_right_commute D T hspan _ ((leftGroup D T hspan).inv_mem hl) r hr
    have h2 := lamT_commute_rightGroup hspan z r hr
    have h3 := left_right_commute D T hspan _
      ((leftGroup D T hspan).inv_mem (smulPerm_mem_leftGroup D T hspan a)) r hr
    calc ((smulPerm a)⁻¹ * e) * r = (smulPerm a)⁻¹ * (l⁻¹ * (lamT T z * r)) := by
          rw [he]; group
      _ = (smulPerm a)⁻¹ * (l⁻¹ * r) * lamT T z := by rw [h2]; group
      _ = (smulPerm a)⁻¹ * r * l⁻¹ * lamT T z := by rw [h1]; group
      _ = r * ((smulPerm a)⁻¹ * e) := by rw [h3, he]; group
  have hfix : ((smulPerm a)⁻¹ * e : Equiv.Perm (Sset D T)) (basePoint D T) = basePoint D T := by
    rw [Equiv.Perm.coe_mul, Function.comp_apply, ← ha]
    simp [smulPerm]
  have h1 := eq_one_of_commute_of_fixes (rightGroup D T hspan) hcomm
    (rightGroup_transitive D T hspan) hfix
  have : lamT T z = l * smulPerm a := by
    rw [he] at h1
    calc lamT T z = l * smulPerm a * ((smulPerm a)⁻¹ * (l⁻¹ * lamT T z)) := by group
      _ = l * smulPerm a := by rw [h1, mul_one]
  rw [this]
  exact (leftGroup D T hspan).mul_mem hl (smulPerm_mem_leftGroup D T hspan a)

/-! ### The relations of the rank-one subgroup -/

omit [Finite J] [P.IsReduced] in
theorem corootChar_mul' (i : J) (s t : Kˣ) :
    ChevalleyData.corootChar (P := P) i (s * t) =
      ChevalleyData.corootChar (P := P) i s * ChevalleyData.corootChar (P := P) i t := by
  apply MonoidHom.ext; intro x
  simp [ChevalleyData.corootChar, mul_zpow]

theorem lamX_mul_left (α : b.support) (z : T.H) (x : T.H × weylPerms b) :
    lamX T α (z * x.1, x.2) = (T.refl α z * (lamX T α x).1, (lamX T α x).2) := by
  unfold lamX
  split_ifs <;> simp [map_mul, mul_assoc]

/-- `λ_α λ(z) = λ(θ_α z) λ_α`. -/
theorem lamWFun_lamTFun (α : b.support) (z : T.H) (q : Sset D T) :
    lamWFun T hspan α (lamTFun T z q) = lamTFun T (T.refl α z) (lamWFun T hspan α q) := by
  have ht := ChevalleyData.torusHom_mem_torusSub (D := D) (K := K) (T.proj (T.refl α z))
  have hcomm := TorusCover.torusHom_proj_refl_mul_wn D (T := T) α z
  have e1 : bruhatN D K (D.wn α * (D.torusHom (T.proj z) * q.1.1)) =
      D.torusHom (T.proj (T.refl α z)) * bruhatN D K (D.wn α * q.1.1) := by
    rw [← mul_assoc, ← hcomm, mul_assoc]
    exact bruhatN_torus_mul D K ht (wn_mul_mem α q)
  have e2 : bruhatN D K (D.torusHom (T.proj z) * q.1.1) =
      D.torusHom (T.proj z) * bruhatN D K q.1.1 :=
    bruhatN_torus_mul D K (ChevalleyData.torusHom_mem_torusSub _) q.2.1
  apply Subtype.ext
  rcases bruhatN_wn_mul_cases D K α q.2.1 with hw | ⟨s, hs⟩
  · have hw' : bruhatN D K (D.wn α * (D.torusHom (T.proj z) * q.1.1)) =
        D.wn α * bruhatN D K (D.torusHom (T.proj z) * q.1.1) := by
      rw [e1, e2, hw, ← mul_assoc, hcomm, mul_assoc]
    rw [lamWFun_of_weyl hspan α (lamTFun T z q) hw']
    change _ = (D.torusHom (T.proj (T.refl α z)) * (lamWFun T hspan α q).1.1,
      (T.refl α z * (lamWFun T hspan α q).1.2.1, (lamWFun T hspan α q).1.2.2))
    rw [lamWFun_of_weyl hspan α q hw]
    refine Prod.ext ?_ (lamX_mul_left α z q.1.2)
    change D.wn α * (D.torusHom (T.proj z) * q.1.1) = _
    rw [← mul_assoc, ← hcomm, mul_assoc]
  · set m := rootValue P (α : J) (T.proj z) with hm
    have hs' : bruhatN D K (D.wn α * (D.torusHom (T.proj z) * q.1.1)) =
        D.torusHom (ChevalleyData.corootChar (P := P) (α : J) (s * m⁻¹)) *
          bruhatN D K (D.torusHom (T.proj z) * q.1.1) := by
      have hch : T.proj (T.refl α z) * ChevalleyData.corootChar (P := P) (α : J) s =
          ChevalleyData.corootChar (P := P) (α : J) (s * m⁻¹) * T.proj z := by
        rw [T.proj_refl, ← hm, corootChar_mul']
        apply MonoidHom.ext; intro x
        simp only [MonoidHom.mul_apply]
        ac_rfl
      calc bruhatN D K (D.wn α * (D.torusHom (T.proj z) * q.1.1)) =
          D.torusHom (T.proj (T.refl α z)) *
            D.torusHom (ChevalleyData.corootChar (P := P) (α : J) s) * bruhatN D K q.1.1 := by
            rw [e1, hs, mul_assoc]
        _ = D.torusHom (ChevalleyData.corootChar (P := P) (α : J) (s * m⁻¹)) *
            D.torusHom (T.proj z) * bruhatN D K q.1.1 := by rw [← map_mul, hch, map_mul]
        _ = _ := by rw [e2, mul_assoc]
    rw [lamWFun_of_torus hspan α (lamTFun T z q) _ hs']
    change _ = (D.torusHom (T.proj (T.refl α z)) * (lamWFun T hspan α q).1.1,
      (T.refl α z * (lamWFun T hspan α q).1.2.1, (lamWFun T hspan α q).1.2.2))
    rw [lamWFun_of_torus hspan α q s hs]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change D.wn α * (D.torusHom (T.proj z) * q.1.1) = _
      rw [← mul_assoc, ← hcomm, mul_assoc]
    · change T.lift α (s * m⁻¹) * (z * q.1.2.1) = T.refl α z * (T.lift α s * q.1.2.1)
      rw [← mul_assoc, ← mul_assoc, T.refl_mul_lift, ← hm]

/-- `λ(z) λ(u) = λ(z̄ u z̄⁻¹) λ(z)`. -/
theorem lamTFun_lamUFun (z : T.H) {u : GL (Fin D.n) K} (hu : u ∈ D.posSub K)
    (hu' : D.torusHom (T.proj z) * u * (D.torusHom (T.proj z))⁻¹ ∈ D.posSub K)
    (q : Sset D T) :
    lamTFun T z (lamUFun T hu q) = lamUFun T hu' (lamTFun T z q) :=
  Subtype.ext (Prod.ext (by
    show D.torusHom (T.proj z) * (u * q.1.1) =
      D.torusHom (T.proj z) * u * (D.torusHom (T.proj z))⁻¹ * (D.torusHom (T.proj z) * q.1.1)
    group) rfl)

/-! ### Relations proved by freeness of the left group -/

variable (D T) in
/-- The point `(1, (1, 1))` of Matsumoto's set. -/
def onePoint : Sset D T :=
  ⟨(1, (1, 1)), (D.chevSub K).one_mem, by
    rw [bruhatN_of_mem_weylSub D K (D.weylSub K).one_mem, piX, map_one, map_one,
      nsec_one D K hspan, one_mul]⟩

include hspan in
theorem piX_one_one : piX D T ((1 : T.H), (1 : weylPerms b)) = 1 := by
  rw [piX, map_one, map_one, nsec_one D K hspan, one_mul]

/-- Two elements of the left group agreeing at one point are equal. -/
theorem eq_of_apply_eq_leftGroup {l l' : Equiv.Perm (Sset D T)} (hl : l ∈ leftGroup D T hspan)
    (hl' : l' ∈ leftGroup D T hspan) {q : Sset D T} (h : l q = l' q) : l = l' :=
  eq_of_apply_eq (leftGroup D T hspan) (rightGroup D T hspan) (left_right_commute D T hspan)
    (rightGroup_transitive D T hspan) hl hl' h

theorem lamWFun_onePoint (α : b.support) :
    (lamWFun T hspan α (onePoint D T hspan)).1 = (D.wn α * 1, lamX T α (1, 1)) := by
  have hβpos := RootPairing.Base.isPos_of_mem_support α.2
  refine Prod.ext (base_lamWFun hspan α _) ?_
  exact lamWFun_snd_of_weyl_rep hspan α (onePoint D T hspan) (D.posMinusSub K α).one_mem
    (D.posSub K).one_mem (a := 0) (by
      show (1 : GL (Fin D.n) K) =
        1 * (D.x α 0 * piX D T ((1 : T.H), (1 : weylPerms b)) * 1)
      rw [ChevalleyData.x_zero, piX_one_one hspan]; group) (Or.inl rfl)

theorem lamX_one_one (α : b.support) :
    lamX T α ((1 : T.H), (1 : weylPerms b)) = (1, wsimple b α) := by
  rw [lamX_of_isPos α _ (by simpa using RootPairing.Base.isPos_of_mem_support α.2), map_one,
    mul_one]

theorem not_isPos_inv_wsimple (α : b.support) :
    ¬ b.IsPos (((wsimple b α : weylPerms b) : Equiv.Perm J)⁻¹ α) := by
  have := (isPos_inv_wsimple_mul_self (1 : weylPerms b) α).not
  rw [mul_one, not_not] at this
  exact this.2 (by simpa using RootPairing.Base.isPos_of_mem_support α.2)

/-- `λ_α² = λ(h̃_α(-1))`. -/
theorem lamW_mul_self (α : b.support) :
    lamW (D := D) T hspan α * lamW T hspan α = lamT T (T.tl α) := by
  apply eq_of_apply_eq_leftGroup hspan ((leftGroup D T hspan).mul_mem
    (lamW_mem_leftGroup D T hspan α) (lamW_mem_leftGroup D T hspan α))
    (lamT_mem_leftGroup hspan _) (q := onePoint D T hspan)
  have h1 := lamWFun_onePoint (D := D) (T := T) hspan α
  rw [Equiv.Perm.coe_mul, Function.comp_apply, lamW_apply, lamW_apply]
  apply Subtype.ext
  have hpi : piX D T (lamWFun T hspan α (onePoint D T hspan)).1.2 = D.wn α := by
    rw [h1, piX_lamX D T hspan, piX_one_one hspan, mul_one]
  have h2 := lamWFun_snd_of_weyl_rep hspan α (lamWFun T hspan α (onePoint D T hspan))
    (D.posMinusSub K α).one_mem (D.posSub K).one_mem (a := 0) (by
      rw [hpi, h1, ChevalleyData.x_zero]; group) (Or.inl rfl)
  refine Prod.ext ?_ ?_
  · rw [base_lamWFun', h1]
    change D.wn α * (D.wn α * 1) = D.torusHom (T.proj (T.tl α)) * 1
    rw [← mul_assoc, ChevalleyData.wn_mul_self, TorusCover.tl, T.proj_lift]
  · rw [h2, h1, lamX_one_one,
      lamX_of_not_isPos α ((1 : T.H), wsimple b α) (not_isPos_inv_wsimple α), wsimple_mul_self,
      map_one, one_mul]
    show (T.tl α, (1 : weylPerms b)) = (T.tl α * 1, 1)
    rw [mul_one]

omit [Finite J] [P.IsReduced] in
theorem x_mem_posSub_simple (α : b.support) (s : K) : D.x α s ∈ D.posSub K :=
  x_mem_posSub D K (RootPairing.Base.isPos_of_mem_support α.2) s

/-- The rank-one relation `n_α x_α(t) n_α = x_α(-t⁻¹) h_α(-t⁻¹) n_α x_α(-t⁻¹)` in the extension. -/
theorem lamW_lamU_lamW (α : b.support) (t : Kˣ) :
    lamW (D := D) T hspan α * lamU T (x_mem_posSub_simple α (t : K)) * lamW T hspan α =
      lamU T (x_mem_posSub_simple α (-((t⁻¹ : Kˣ) : K))) * lamT T (T.lift α (-t⁻¹)) *
        lamW T hspan α * lamU T (x_mem_posSub_simple α (-((t⁻¹ : Kˣ) : K))) := by
  have hL := leftGroup D T hspan
  apply eq_of_apply_eq_leftGroup hspan
    ((leftGroup D T hspan).mul_mem ((leftGroup D T hspan).mul_mem
      (lamW_mem_leftGroup D T hspan α) (lamU_mem_leftGroup D T hspan _))
      (lamW_mem_leftGroup D T hspan α))
    ((leftGroup D T hspan).mul_mem ((leftGroup D T hspan).mul_mem
      ((leftGroup D T hspan).mul_mem (lamU_mem_leftGroup D T hspan _) (lamT_mem_leftGroup hspan _))
      (lamW_mem_leftGroup D T hspan α)) (lamU_mem_leftGroup D T hspan _))
    (q := onePoint D T hspan)
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, lamW_apply, lamU_apply, lamT_apply]
  have h1 := lamWFun_onePoint (D := D) (T := T) hspan α
  have hpi1 : piX D T (lamWFun T hspan α (onePoint D T hspan)).1.2 = D.wn α := by
    rw [h1, piX_lamX D T hspan, piX_one_one hspan, mul_one]
  have hσ1 : (lamWFun T hspan α (onePoint D T hspan)).1.2.2 = wsimple b α := by
    rw [h1, lamX_one_one]
  -- the left-hand side
  have hL3 := lamWFun_snd_of_torus_rep hspan α
    (lamUFun T (x_mem_posSub_simple α (t : K)) (lamWFun T hspan α (onePoint D T hspan)))
    (D.posMinusSub K α).one_mem (D.posSub K).one_mem t (by
      show D.x α (t : K) * (lamWFun T hspan α (onePoint D T hspan)).1.1 = _
      rw [base_lamWFun', show (lamUFun T (x_mem_posSub_simple α (t : K))
        (lamWFun T hspan α (onePoint D T hspan))).1.2 =
          (lamWFun T hspan α (onePoint D T hspan)).1.2 from rfl, hpi1]
      show D.x α (t : K) * (D.wn α * 1) = _
      group) (by
      show ¬ b.IsPos (((lamWFun T hspan α (onePoint D T hspan)).1.2.2 : Equiv.Perm J)⁻¹ α)
      rw [hσ1]; exact not_isPos_inv_wsimple α)
  -- the right-hand side
  have hR2 := lamWFun_snd_of_weyl_rep hspan α
    (lamUFun T (x_mem_posSub_simple α (-((t⁻¹ : Kˣ) : K))) (onePoint D T hspan))
    (D.posMinusSub K α).one_mem (D.posSub K).one_mem (a := -((t⁻¹ : Kˣ) : K)) (by
      show D.x α (-((t⁻¹ : Kˣ) : K)) * 1 =
        1 * (D.x α (-((t⁻¹ : Kˣ) : K)) * piX D T ((1 : T.H), (1 : weylPerms b)) * 1)
      rw [piX_one_one hspan]; group)
    (Or.inr (by
      show b.IsPos (((1 : weylPerms b) : Equiv.Perm J)⁻¹ α)
      simpa using RootPairing.Base.isPos_of_mem_support α.2))
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rw [base_lamWFun']
    show D.wn α * (D.x α (t : K) * (lamWFun T hspan α (onePoint D T hspan)).1.1) =
      D.x α (-((t⁻¹ : Kˣ) : K)) * (D.torusHom (T.proj (T.lift α (-t⁻¹))) *
        (lamWFun T hspan α (lamUFun T (x_mem_posSub_simple α (-((t⁻¹ : Kˣ) : K)))
          (onePoint D T hspan))).1.1)
    rw [base_lamWFun', base_lamWFun', T.proj_lift]
    show D.wn α * (D.x α (t : K) * (D.wn α * 1)) =
      D.x α (-((t⁻¹ : Kˣ) : K)) * (D.torusHom (ChevalleyData.corootChar (P := P) (α : J) (-t⁻¹)) *
        (D.wn α * (D.x α (-((t⁻¹ : Kˣ) : K)) * 1)))
    have e1 := wn_mul_x D K α t
    have e2 := wn_mul_x_self D K α (-((t⁻¹ : Kˣ) : K))
    rw [neg_neg] at e2
    calc D.wn α * (D.x α (t : K) * (D.wn α * 1)) = D.wn α * D.x α (t : K) * D.wn α := by group
      _ = D.x α (-((t⁻¹ : Kˣ) : K)) *
          D.torusHom (ChevalleyData.corootChar (P := P) (α : J) (-t⁻¹)) *
          (D.x (P.reflectionPerm α α) ((t⁻¹ : Kˣ) : K) * D.wn α) := by rw [e1]; group
      _ = _ := by rw [← e2]; group
  · rw [hL3]
    show (T.lift α (-t⁻¹) * (lamWFun T hspan α (onePoint D T hspan)).1.2.1,
      (lamWFun T hspan α (onePoint D T hspan)).1.2.2) =
      (T.lift α (-t⁻¹) * (lamWFun T hspan α (lamUFun T (x_mem_posSub_simple α (-((t⁻¹ : Kˣ) : K)))
          (onePoint D T hspan))).1.2.1,
        (lamWFun T hspan α (lamUFun T (x_mem_posSub_simple α (-((t⁻¹ : Kˣ) : K)))
          (onePoint D T hspan))).1.2.2)
    rw [hR2, h1]
    rfl

end Sset

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
